/- Derived from lefttosolve2/open-math-agents (Apache-2.0).
   Original statement A338423 by @flash631, proof by @cdev9.
   Modified for A338422. See NOTICE for the file history. -/
import Basics
set_option maxHeartbeats 3000000
namespace OMA.Aux338423
open OMA.S_oeis_a338423

def cr_mulr (r : ℝ) (u v : ℂ) : cr (r * u) v = r * cr u v := by
  simp [cr]; grind
def cr_mulr' (r : ℝ) (u v : ℂ) : cr u (r * v) = r * cr u v := by
  simp [cr]; grind

def cram {A F w : ℂ} {t u : ℝ} (h : (t : ℂ) * A = w + u * F) :
    t * cr A F = cr w F ∧ u * cr A F = cr w A := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  simp only [cr]
  constructor
  · linear_combination F.im * h1 - F.re * h2
  · linear_combination A.im * h1 - A.re * h2

def cram' {A F w : ℂ} {t u : ℝ} (h0 : cr A F ≠ 0) (h1 : t * cr A F = cr w F) (h2 : u * cr A F = cr w A) :
    (t : ℂ) * A = w + u * F := by
  simp only [cr] at *
  apply Complex.ext
  · simp
    apply mul_right_cancel₀ h0
    linear_combination A.re * h1 - F.re * h2
  · simp
    apply mul_right_cancel₀ h0
    linear_combination A.im * h1 - F.im * h2

def sn_neg (n : ℕ) (x : ℤ) : sn n (-x) = - sn n x := by
  rw [sn, sn, ← Real.sin_neg]; congr 1; push_cast; grind
def fin4_add : ∀ d e : Fin 4, d ≠ 0 → d + e = 0 → d.val + e.val = 4 := by decide

/-- sign form of the hit condition -/
def hitS (n : ℕ) (d : Fin 4) (k l : ℕ) : Prop :=
  let a : ℤ := 8 * k
  let f : ℤ := 2 * d.val * n + 8 * l
  let s1 := sn n (f - a)
  let s2 := sn n (f - (2 + d.val) * n)
  let s3 := sn n (a - (2 + d.val) * n)
  ((0 < s1 ∧ 0 < s2 ∧ 0 < s3) ∨ (s1 < 0 ∧ s2 < 0 ∧ s3 < 0)) ∧
  (∀ e : Fin 4, e ≠ 0 → e ≠ d → 8 * k = (2 + e.val) * n → 0 < sn n (f - (2 * d.val * n + (2 + (e - d).val) * n)) * s1) ∧
  (∀ e : Fin 4, e ≠ 0 → d + e ≠ 0 → 8 * l = (2 + e.val) * n → 0 < sn n ((2 + (d + e).val) * n - a) * s1)

def pos_of_mul {r x s : ℝ} {p : ℝ} (hp : 0 < p) (hr : 0 < r) (h : x * s = r * p * s) (hs : s ≠ 0) : 0 < x := by
  have := mul_right_cancel₀ hs h
  rw [this]; positivity

def hit_iff {n : ℕ} (hn : 0 < n) (d : Fin 4) (hd : d ≠ 0) (k l : Fin n) (t : ℝ) :
    (IntT 0 k t ∧ zf 0 k t ∈ trace d l ∧ cr (direction 0 k) (direction d l) ≠ 0) ↔
    hitS n d k.val l.val ∧ t * sn n (2 * d.val * n + 8 * l.val - 8 * k.val) = rr d * sn n (2 * d.val * n + 8 * l.val - (2 + d.val) * n) := by
  have hA : direction (0 : Fin 4) k = E n (8 * k.val) := by rw [dir_E hn]; simp
  have hF := dir_E hn d l
  have hw := source_sub_one hn d hd
  have c1 : cr (E n (8 * k.val)) (E n (2 * d.val * n + 8 * l.val)) = sn n (2 * d.val * n + 8 * l.val - 8 * k.val) := cr_E _ _ _
  have c2 : cr (source d - 1) (E n (2 * d.val * n + 8 * l.val)) = rr d * sn n (2 * d.val * n + 8 * l.val - (2 + d.val) * n) := by
    rw [hw, cr_mulr, cr_E]
  have c3 : cr (source d - 1) (E n (8 * k.val)) = rr d * sn n (8 * k.val - (2 + d.val) * n) := by
    rw [hw, cr_mulr, cr_E]
  have s0 : source 0 = 1 := rfl
  have hzk : ∀ t : ℝ, zf 0 k t = 1 + t * E n (8 * k.val) := fun t => by rw [zf, hA, s0]
  have hzl : ∀ t : ℝ, zf d l t = source d + t * E n (2 * d.val * n + 8 * l.val) := fun t => by rw [zf, hF]
  have hr := rr_pos d
  -- blocking identities
  have b1 : ∀ e : Fin 4, e ≠ 0 → e ≠ d → 8 * k.val = (2 + e.val) * n → ∀ t u : ℝ,
      (t : ℂ) * E n (8 * k.val) = (source d - 1) + u * E n (2 * d.val * n + 8 * l.val) →
      (rr e - t) * sn n (2 * d.val * n + 8 * l.val - 8 * k.val) =
        rr (e - d) * sn n (2 * d.val * n + 8 * l.val - (2 * d.val * n + (2 + (e - d).val) * n)) := by
    intro e he hed hk t u h
    have h1 := source_sub hn d (e - d) (sub_ne_zero.2 hed)
    rw [← fin4_sub] at h1
    have h2 := (zf_hit hn 0 e he k _ (rr_pos e)).2 ⟨hk, rfl⟩
    rw [hzk, zero_add] at h2
    have : ((rr e - t : ℝ) : ℂ) * E n (8 * k.val) = (source e - source d) + ((-u : ℝ) : ℂ) * E n (2 * d.val * n + 8 * l.val) := by
      push_cast; linear_combination h2 - h
    have hc := (cram this).1
    rwa [h1, cr_mulr, cr_E, cr_E] at hc
  have b2 : ∀ e : Fin 4, e ≠ 0 → d + e ≠ 0 → 8 * l.val = (2 + e.val) * n → ∀ t u : ℝ,
      (t : ℂ) * E n (8 * k.val) = (source d - 1) + u * E n (2 * d.val * n + 8 * l.val) →
      (rr e - u) * sn n (2 * d.val * n + 8 * l.val - 8 * k.val) =
        rr (d + e) * sn n ((2 + (d + e).val) * n - 8 * k.val) := by
    intro e he hed hl t u h
    have h1 := source_sub_one hn (d + e) hed
    have h2 := (zf_hit hn d e he l _ (rr_pos e)).2 ⟨hl, rfl⟩
    rw [hzl] at h2
    have : ((t : ℝ) : ℂ) * E n (8 * k.val) = (source (d + e) - 1) + ((u - rr e : ℝ) : ℂ) * E n (2 * d.val * n + 8 * l.val) := by
      push_cast; linear_combination h + h2
    have hc := (cram this).2
    rw [h1, cr_mulr, cr_E, cr_E, ← neg_sub ((2 + ((d + e).val : ℤ)) * n) (8 * k.val), sn_neg] at hc
    grind
  rw [hA, hF, c1]
  simp only [hitS]
  constructor
  · rintro ⟨hi, htr, hc⟩
    obtain ⟨u, hu, e⟩ := trace_int htr hi.ne
    have h : (t : ℂ) * E n (8 * k.val) = (source d - 1) + u * E n (2 * d.val * n + 8 * l.val) := by
      rw [hzk, hzl] at e; linear_combination e
    obtain ⟨e1, e2⟩ := cram h
    rw [c1, c2] at e1
    rw [c1, c3] at e2
    rw [IntT_iff hn] at hi hu
    refine ⟨⟨?_, fun e he hed hk => ?_, fun e he hed hl => ?_⟩, e1⟩
    · rcases lt_or_gt_of_ne hc with h1 | h1
      · right
        refine ⟨h1, ?_, ?_⟩
        · have : rr d * sn n (2 * d.val * n + 8 * l.val - (2 + d.val) * n) < 0 := e1 ▸ mul_neg_of_pos_of_neg hi.1 h1
          exact (pos_iff_neg_of_mul_neg this).1 hr
        · have : rr d * sn n (8 * k.val - (2 + d.val) * n) < 0 := e2 ▸ mul_neg_of_pos_of_neg hu.1 h1
          exact (pos_iff_neg_of_mul_neg this).1 hr
      · left
        refine ⟨h1, ?_, ?_⟩
        · have : 0 < rr d * sn n (2 * d.val * n + 8 * l.val - (2 + d.val) * n) := e1 ▸ mul_pos hi.1 h1
          exact (pos_iff_pos_of_mul_pos this).1 hr
        · have : 0 < rr d * sn n (8 * k.val - (2 + d.val) * n) := e2 ▸ mul_pos hu.1 h1
          exact (pos_iff_pos_of_mul_pos this).1 hr
    · have h1 := b1 e he hed hk t u h
      have h2 := hi.2 e he hk
      have h3 := mul_pos (sub_pos.2 h2) (mul_self_pos.2 hc)
      rw [← mul_assoc, h1, mul_assoc] at h3
      exact (pos_iff_pos_of_mul_pos h3).1 (rr_pos _)
    · have h1 := b2 e he hed hl t u h
      have h2 := hu.2 e he hl
      have h3 := mul_pos (sub_pos.2 h2) (mul_self_pos.2 hc)
      rw [← mul_assoc, h1, mul_assoc] at h3
      exact (pos_iff_pos_of_mul_pos h3).1 (rr_pos _)
  · rintro ⟨⟨hs, hb1, hb2⟩, e1⟩
    have hc : sn n (2 * d.val * n + 8 * l.val - 8 * k.val) ≠ 0 := by
      rcases hs with h | h
      · exact h.1.ne'
      · exact h.1.ne
    obtain ⟨u, hu⟩ : ∃ u, u = rr d * sn n (8 * k.val - (2 + d.val) * n) / sn n (2 * d.val * n + 8 * l.val - 8 * k.val) := ⟨_, rfl⟩
    have e2 : u * sn n (2 * d.val * n + 8 * l.val - 8 * k.val) = rr d * sn n (8 * k.val - (2 + d.val) * n) := by
      rw [hu, div_mul_cancel₀ _ hc]
    have h : (t : ℂ) * E n (8 * k.val) = (source d - 1) + u * E n (2 * d.val * n + 8 * l.val) := by
      apply cram'
      · rwa [c1]
      · rw [c1, c2, e1]
      · rw [c1, c3, e2]
    have ht0 : 0 < t := by
      rcases hs with h | h
      · exact (pos_iff_pos_of_mul_pos (e1 ▸ mul_pos hr h.2.1)).2 h.1
      · by_contra hcc
        have := mul_neg_of_pos_of_neg hr h.2.1
        rw [← e1] at this
        have := mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hcc) h.1.le
        grind
    have hu0 : 0 < u := by
      rcases hs with h | h
      · exact (pos_iff_pos_of_mul_pos (e2 ▸ mul_pos hr h.2.2)).2 h.1
      · by_contra hcc
        have := mul_neg_of_pos_of_neg hr h.2.2
        rw [← e2] at this
        have := mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hcc) h.1.le
        grind
    have sq : ∀ x y z w : ℝ, 0 < z → 0 < w * y → x * y = z * w → 0 < x := by
      intro x y z w hz hw e
      have : 0 < x * (y * y) := by rw [← mul_assoc, e, mul_assoc]; positivity
      by_contra hcc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcc) (mul_self_nonneg y)
      grind
    have hik : IntT 0 k t := by
      rw [IntT_iff hn]
      refine ⟨ht0, fun e he hk => ?_⟩
      by_cases hed : e = d
      · exfalso
        subst hed
        have : sn n (8 * k.val - (2 + e.val) * n) = 0 := by
          rw [sn_zero_iff hn]; exact ⟨0, by rw [mul_zero, sub_eq_zero]; exact_mod_cast hk⟩
        rw [this] at hs
        rcases hs with h | h <;> exact absurd h.2.2 (lt_irrefl _)
      · have := sq _ _ _ _ (rr_pos _) (hb1 e he hed hk) (b1 e he hed hk t u h)
        grind
    have hil : IntT d l u := by
      rw [IntT_iff hn]
      refine ⟨hu0, fun e he hl => ?_⟩
      by_cases hed : d + e = 0
      · exfalso
        have : sn n (2 * d.val * n + 8 * l.val - (2 + d.val) * n) = 0 := by
          rw [sn_zero_iff hn]
          have h4 : d.val + e.val = 4 := by
            exact fin4_add _ _ hd hed
          have hl' : (8 * (l.val : ℤ)) = (2 + e.val) * n := by exact_mod_cast hl
          have h4' : (d.val : ℤ) + e.val = 4 := by exact_mod_cast h4
          refine ⟨1, ?_⟩
          rw [hl']
          linear_combination (n : ℤ) * h4'
        rw [this] at hs
        rcases hs with h | h <;> exact absurd h.2.1 (lt_irrefl _)
      · have := sq _ _ _ _ (rr_pos _) (hb2 e he hed hl) (b2 e he hed hl t u h)
        grind
    refine ⟨hik, ?_, hc⟩
    have : zf 0 k t = zf d l u := by rw [hzk, hzl]; linear_combination h
    rw [this]; exact hil.trace

def h1 (n k l : ℕ) : Prop :=
  (8 * k < 3 * n ∧ ((5 * n < 8 * l ∧ 8 * l < 8 * k + 6 * n) ∨ 8 * l + 2 * n < 8 * k)) ∨
  (3 * n < 8 * k ∧ 8 * k < 7 * n ∧ 8 * k < 8 * l + 2 * n ∧ 8 * l < 5 * n ∧ ¬ (8 * k = 4 * n ∧ 8 * l ≤ 3 * n) ∧
    ¬ (8 * l = 3 * n ∧ 4 * n < 8 * k) ∧ ¬ (8 * l = 4 * n ∧ 5 * n ≤ 8 * k) ∧ ¬ (8 * k = 5 * n ∧ 8 * l ≤ 4 * n)) ∨
  (7 * n < 8 * k ∧ 5 * n < 8 * l ∧ 8 * l + 2 * n < 8 * k)
instance (n k l : ℕ) : Decidable (h1 n k l) := by unfold h1; infer_instance

def h2 (n k l : ℕ) : Prop :=
  (0 < k ∧ 8 * k < 4 * n ∧ 4 * n < 8 * l ∧ 8 * l < 8 * k + 4 * n ∧ (8 * k = 3 * n → 8 * l < 5 * n) ∧
    ¬ (8 * l = 5 * n ∧ 8 * k < 3 * n)) ∨
  (4 * n < 8 * k ∧ 8 * k < 8 * l + 4 * n ∧ 8 * l < 4 * n ∧ (8 * k = 5 * n → 3 * n < 8 * l) ∧
    ¬ (8 * l = 3 * n ∧ 5 * n < 8 * k))
instance (n k l : ℕ) : Decidable (h2 n k l) := by unfold h2; infer_instance

def ng (n k : ℕ) : ℕ := if k = 0 then 0 else n - k
def h3 (n k l : ℕ) : Prop := h1 n (ng n k) (ng n l)
instance (n k l : ℕ) : Decidable (h3 n k l) := by unfold h3; infer_instance

def mul_sign {x y : ℝ} : 0 < x * y ↔ (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0) := mul_pos_iff

def f4all {p : Fin 4 → Prop} : (∀ e, p e) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨a, b, c, d⟩ e; fin_cases e <;> assumption

def core1 (n x y k l : ℕ) (A B : Prop) (hx : x < 8 * n) (hy : y < 8 * n) (hn : 0 < n)
    (hA : A ↔ (y + 6 * n < x ∨ (x < y + 2 * n ∧ y < x + 2 * n) ∨ x + 6 * n < y))
    (hB : B ↔ ((x < y + 6 * n ∧ y + 2 * n < x) ∨ (x + 2 * n < y ∧ y < x + 6 * n)))
    (hk : 0 < k ↔ 0 < x) (hl : 0 < l ↔ 0 < y) :
   (A ∧ (1 * n < y ∧ y < 5 * n) ∧ 3 * n < x ∧ x < 7 * n ∨
        B ∧ (y < 1 * n ∨ 5 * n < y) ∧ (x < 3 * n ∨ 7 * n < x)) ∧
      ((x = 4 * n → (3 * n < y ∧ y < 7 * n) ∧ A ∨ (y < 3 * n ∨ 7 * n < y) ∧ B) ∧
          (x = 5 * n → 4 * n < y ∧ A ∨ (0 < l ∧ y < 4 * n) ∧ B)) ∧
        (y = 3 * n → (0 < k ∧ x < 4 * n) ∧ A ∨ 4 * n < x ∧ B) ∧
          (y = 4 * n → (1 * n < x ∧ x < 5 * n) ∧ A ∨ (5 * n < x ∨ x < 1 * n) ∧ B) ↔
    x < 3 * n ∧ (5 * n < y ∧ y < x + 6 * n ∨ y + 2 * n < x) ∨
      3 * n < x ∧ x < 7 * n ∧ x < y + 2 * n ∧ y < 5 * n ∧
                ¬(x = 4 * n ∧ y ≤ 3 * n) ∧
                  ¬(y = 3 * n ∧ 4 * n < x) ∧
                    ¬(y = 4 * n ∧ 5 * n ≤ x) ∧ ¬(x = 5 * n ∧ y ≤ 4 * n) ∨
        7 * n < x ∧ 5 * n < y ∧ y + 2 * n < x := by
  rw [hk, hl]
  by_cases a : A <;> by_cases b : B <;> simp only [a, b, true_iff, false_iff, true_and, and_true, false_and, and_false, or_false, false_or] at hA hB ⊢ <;> clear a b hk hl k l A B
  · exfalso; lia
  · clear hB
    constructor
    · rintro ⟨⟨⟨a, b⟩, c, d⟩, ⟨b1, b2⟩, b3, b4⟩
      right; left
      have w : x < y + 2 * n := by clear b1 b2 b3 b4; lia
      clear hA
      exact ⟨c, d, w, b, fun h => absurd (b1 h.1).1 (by lia), fun h => absurd (b3 h.1).2 (by lia),
        fun h => absurd (b4 h.1).2 (by lia), fun h => absurd (b2 h.1) (by lia)⟩
    · intro h
      have h' : 3 * n < x ∧ x < 7 * n ∧ x < y + 2 * n ∧ y < 5 * n ∧
                ¬(x = 4 * n ∧ y ≤ 3 * n) ∧
                  ¬(y = 3 * n ∧ 4 * n < x) ∧
                    ¬(y = 4 * n ∧ 5 * n ≤ x) ∧ ¬(x = 5 * n ∧ y ≤ 4 * n) := by
        rcases h with h | h | h
        · exfalso; lia
        · exact h
        · exfalso; lia
      clear h hA
      obtain ⟨a, b, c, d, f1, f2, f3, f4⟩ := h'
      refine ⟨⟨⟨?_, d⟩, a, b⟩, ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ 
      · clear f1 f2 f3 f4; lia
      · clear f2 f3 f4; lia
      · clear f2 f3 f4; lia
      · clear f2 f3 f1; lia
      · clear f1 f3 f4; lia
      · by_contra hc; have : 4 * n < x ∨ x = 4 * n := by lia
        rcases this with h' | h'
        · exact f2 ⟨h, h'⟩
        · exact f1 ⟨h', h.le⟩
      · clear f1 f2 f3 f4; lia
      · clear f1 f2 f4; lia
  · clear hA
    constructor
    · rintro ⟨⟨a, c⟩, -⟩
      omega
    · intro h
      have : x < 3 * n ∧ (5 * n < y ∧ y < x + 6 * n ∨ y + 2 * n < x) ∨ 7 * n < x ∧ 5 * n < y ∧ y + 2 * n < x := by
        rcases h with h | h | h
        · exact Or.inl h
        · exfalso; lia
        · exact Or.inr h
      clear h hB
      refine ⟨⟨by lia, by lia⟩, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩ <;> lia
  · intro h
    rcases h with h | h | h
    · lia
    · have h' : 3 * n < x ∧ x < 7 * n ∧ x < y + 2 * n ∧ y < 5 * n := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      clear h hB; lia
    · lia

def hitS1 {n : ℕ} (hn : 0 < n) (k l : ℕ) (hk : k < n) (hl : l < n) : hitS n 1 k l ↔ h1 n k l := by
  simp only [hitS, f4all, h1, ne_eq, not_true_eq_false, false_imp_iff, true_and, 
    show ((1 : Fin 4) + 1).val = 2 from rfl, show ((1 : Fin 4) + 2).val = 3 from rfl, show ((1 : Fin 4) + 3) = 0 from rfl,
    show ((2 : Fin 4) - 1).val = 1 from rfl, show ((3 : Fin 4) - 1).val = 2 from rfl,
    show ((1 : Fin 4)).val = 1 from rfl, show ((2 : Fin 4)).val = 2 from rfl, show ((3 : Fin 4)).val = 3 from rfl,
    show (1 : Fin 4) ≠ 0 from by decide, show (2 : Fin 4) ≠ 0 from by decide, show (3 : Fin 4) ≠ 0 from by decide,
    show (2 : Fin 4) ≠ 1 from by decide, show (3 : Fin 4) ≠ 1 from by decide, show ((1 : Fin 4) + 1) ≠ 0 from by decide,
    show ((1 : Fin 4) + 2) ≠ 0 from by decide, not_false_eq_true, forall_true_left, and_true]
  simp only [mul_sign]
  push_cast
  have p := fun x h h' => sn_pos_iff hn x h h'
  have q := fun x h h' => sn_neg_iff hn x h h'
  have p0 : 0 < sn n (2 * ↑n + 8 * ↑l - 8 * ↑k) ↔ ((8 * l + 6 * n < 8 * k) ∨ (8 * k < 8 * l + 2 * n ∧ 8 * l < 8 * k + 2 * n) ∨ (8 * k + 6 * n < 8 * l)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q0 : sn n (2 * ↑n + 8 * ↑l - 8 * ↑k) < 0 ↔ ((8 * k < 8 * l + 6 * n ∧ 8 * l + 2 * n < 8 * k) ∨ (8 * k + 2 * n < 8 * l ∧ 8 * l < 8 * k + 6 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p1 : 0 < sn n (2 * ↑n + 8 * ↑l - 3 * ↑n) ↔ ((1 * n < 8 * l ∧ 8 * l < 5 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q1 : sn n (2 * ↑n + 8 * ↑l - 3 * ↑n) < 0 ↔ ((8 * l < 1 * n) ∨ (5 * n < 8 * l)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p2 : 0 < sn n (8 * ↑k - 3 * ↑n) ↔ ((3 * n < 8 * k ∧ 8 * k < 7 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q2 : sn n (8 * ↑k - 3 * ↑n) < 0 ↔ ((8 * k < 3 * n) ∨ (7 * n < 8 * k)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p3 : 0 < sn n (2 * ↑n + 8 * ↑l - (2 * ↑n + 3 * ↑n)) ↔ ((3 * n < 8 * l ∧ 8 * l < 7 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q3 : sn n (2 * ↑n + 8 * ↑l - (2 * ↑n + 3 * ↑n)) < 0 ↔ ((8 * l < 3 * n) ∨ (7 * n < 8 * l)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p4 : 0 < sn n (2 * ↑n + 8 * ↑l - (2 * ↑n + 4 * ↑n)) ↔ ((4 * n < 8 * l)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q4 : sn n (2 * ↑n + 8 * ↑l - (2 * ↑n + 4 * ↑n)) < 0 ↔ ((0 < l ∧ 8 * l < 4 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p5 : 0 < sn n (4 * ↑n - 8 * ↑k) ↔ ((0 < k ∧ 8 * k < 4 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q5 : sn n (4 * ↑n - 8 * ↑k) < 0 ↔ ((4 * n < 8 * k)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p6 : 0 < sn n (5 * ↑n - 8 * ↑k) ↔ ((1 * n < 8 * k ∧ 8 * k < 5 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q6 : sn n (5 * ↑n - 8 * ↑k) < 0 ↔ ((5 * n < 8 * k) ∨ (8 * k < 1 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  simp only [p0, q0, p1, q1, p2, q2, p3, q3, p4, q4, p5, q5, p6, q6]
  clear p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 p5 q5 p6 q6 p q
  exact core1 n (8 * k) (8 * l) k l _ _ (by lia) (by lia) hn Iff.rfl Iff.rfl (by lia) (by lia)

def core2 (n x y k l : ℕ) (A B : Prop) (hx : x < 8 * n) (hy : y < 8 * n)
    (hA : A ↔ ((x < y + 4 * n ∧ y < x + 0 * n) ∨ x + 4 * n < y))
    (hB : B ↔ (y + 4 * n < x ∨ (x + 0 * n < y ∧ y < x + 4 * n)))
    (hk : 0 < k ↔ 0 < x) (hl : 0 < l ↔ 0 < y) :
   (A ∧ (0 < l ∧ y < 4 * n) ∧ 4 * n < x ∨ B ∧ 4 * n < y ∧ 0 < k ∧ x < 4 * n) ∧
      ((x = 3 * n → (y < 1 * n ∨ 5 * n < y) ∧ A ∨ (1 * n < y ∧ y < 5 * n) ∧ B) ∧
          (x = 5 * n → (3 * n < y ∧ y < 7 * n) ∧ A ∨ (y < 3 * n ∨ 7 * n < y) ∧ B)) ∧
        (y = 3 * n → (1 * n < x ∧ x < 5 * n) ∧ A ∨ (5 * n < x ∨ x < 1 * n) ∧ B) ∧
          (y = 5 * n → (7 * n < x ∨ x < 3 * n) ∧ A ∨ (3 * n < x ∧ x < 7 * n) ∧ B) ↔
    0 < k ∧ x < 4 * n ∧ 4 * n < y ∧ y < x + 4 * n ∧ (x = 3 * n → y < 5 * n) ∧ ¬(y = 5 * n ∧ x < 3 * n) ∨
      4 * n < x ∧ x < y + 4 * n ∧ y < 4 * n ∧ (x = 5 * n → 3 * n < y) ∧ ¬(y = 3 * n ∧ 5 * n < x) := by
  rw [hk, hl]
  by_cases a : A <;> by_cases b : B <;> simp only [a, b, true_iff, false_iff, true_and, and_true, false_and, and_false, or_false, false_or] at hA hB ⊢ <;> clear a b hk hl k l A B
  · exfalso; lia
  · clear hB
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨b1, b2⟩, b3, b4⟩
      right
      have w : x < y + 4 * n := by clear b1 b2 b3 b4; lia
      clear hA
      exact ⟨c, w, b, fun h => (b2 h).1, fun h => absurd (b3 h.1).2 (by lia)⟩
    · intro h
      have h' : 4 * n < x ∧ x < y + 4 * n ∧ y < 4 * n ∧ (x = 5 * n → 3 * n < y) ∧ ¬(y = 3 * n ∧ 5 * n < x) := by
        rcases h with h | h
        · exfalso; lia
        · exact h
      clear h hA
      obtain ⟨a, b, c, d, f⟩ := h'
      refine ⟨⟨⟨?_, c⟩, a⟩, ⟨fun h => ?_, fun h => ⟨d h, ?_⟩⟩, fun h => ⟨?_, ?_⟩, fun h => ?_⟩
      · clear d f; lia
      · clear d f; lia
      · clear d f; lia
      · clear d f; lia
      · by_contra hc; have : 5 * n < x ∨ x = 5 * n := by clear d f; lia
        rcases this with h' | h'
        · exact f ⟨h, h'⟩
        · have := d h'; lia
      · clear d f; lia
  · clear hA
    constructor
    · rintro ⟨⟨a, b, c⟩, ⟨b1, b2⟩, b3, b4⟩
      left
      have w : y < x + 4 * n := by clear b1 b2 b3 b4; lia
      clear hB
      exact ⟨b, c, a, w, fun h => (b1 h).2, fun h => absurd (b4 h.1).1 (by lia)⟩
    · intro h
      have h' : 0 < x ∧ x < 4 * n ∧ 4 * n < y ∧ y < x + 4 * n ∧ (x = 3 * n → y < 5 * n) ∧ ¬(y = 5 * n ∧ x < 3 * n) := by
        rcases h with h | h
        · exact h
        · exfalso; lia
      clear h hB
      obtain ⟨a, b, c, e, d, f⟩ := h'
      refine ⟨⟨c, a, b⟩, ⟨fun h => ⟨?_, d h⟩, fun h => ?_⟩, fun h => ?_, fun h => ⟨?_, ?_⟩⟩
      · clear d f; lia
      · clear d f; lia
      · clear d f; lia
      · by_contra hc; have : x < 3 * n ∨ x = 3 * n := by clear d f; lia
        rcases this with h' | h'
        · exact f ⟨h, h'⟩
        · have := d h'; lia
      · clear d f; lia
  · intro h
    rcases h with ⟨a, b, c, d, -⟩ | ⟨a, b, c, -⟩
    · lia
    · lia

def hitS2 {n : ℕ} (hn : 0 < n) (k l : ℕ) (hk : k < n) (hl : l < n) : hitS n 2 k l ↔ h2 n k l := by
  simp only [hitS, f4all, h2, ne_eq, not_true_eq_false, false_imp_iff, true_and, 
    show ((2 : Fin 4) + 1).val = 3 from rfl, show ((2 : Fin 4) + 3).val = 1 from rfl, show ((2 : Fin 4) + 2) = 0 from rfl,
    show ((1 : Fin 4) - 2).val = 3 from rfl, show ((3 : Fin 4) - 2).val = 1 from rfl,
    show ((1 : Fin 4)).val = 1 from rfl, show ((2 : Fin 4)).val = 2 from rfl, show ((3 : Fin 4)).val = 3 from rfl,
    show (1 : Fin 4) ≠ 0 from by decide, show (2 : Fin 4) ≠ 0 from by decide, show (3 : Fin 4) ≠ 0 from by decide,
    show (1 : Fin 4) ≠ 2 from by decide, show (3 : Fin 4) ≠ 2 from by decide, show ((2 : Fin 4) + 1) ≠ 0 from by decide,
    show ((2 : Fin 4) + 3) ≠ 0 from by decide, not_false_eq_true, forall_true_left, and_true]
  simp only [mul_sign]
  push_cast
  have p := fun x h h' => sn_pos_iff hn x h h'
  have q := fun x h h' => sn_neg_iff hn x h h'
  have p0 : 0 < sn n (4 * ↑n + 8 * ↑l - 8 * ↑k) ↔ ((8 * k < 8 * l + 4 * n ∧ 8 * l < 8 * k + 0 * n) ∨ (8 * k + 4 * n < 8 * l)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q0 : sn n (4 * ↑n + 8 * ↑l - 8 * ↑k) < 0 ↔ ((8 * l + 4 * n < 8 * k) ∨ (8 * k + 0 * n < 8 * l ∧ 8 * l < 8 * k + 4 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p1 : 0 < sn n (4 * ↑n + 8 * ↑l - 4 * ↑n) ↔ ((0 < l ∧ 8 * l < 4 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q1 : sn n (4 * ↑n + 8 * ↑l - 4 * ↑n) < 0 ↔ ((4 * n < 8 * l)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p2 : 0 < sn n (8 * ↑k - 4 * ↑n) ↔ ((4 * n < 8 * k)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q2 : sn n (8 * ↑k - 4 * ↑n) < 0 ↔ ((0 < k ∧ 8 * k < 4 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p3 : 0 < sn n (4 * ↑n + 8 * ↑l - (4 * ↑n + 5 * ↑n)) ↔ ((8 * l < 1 * n) ∨ (5 * n < 8 * l)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q3 : sn n (4 * ↑n + 8 * ↑l - (4 * ↑n + 5 * ↑n)) < 0 ↔ ((1 * n < 8 * l ∧ 8 * l < 5 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p4 : 0 < sn n (4 * ↑n + 8 * ↑l - (4 * ↑n + 3 * ↑n)) ↔ ((3 * n < 8 * l ∧ 8 * l < 7 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q4 : sn n (4 * ↑n + 8 * ↑l - (4 * ↑n + 3 * ↑n)) < 0 ↔ ((8 * l < 3 * n) ∨ (7 * n < 8 * l)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p5 : 0 < sn n (5 * ↑n - 8 * ↑k) ↔ ((1 * n < 8 * k ∧ 8 * k < 5 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q5 : sn n (5 * ↑n - 8 * ↑k) < 0 ↔ ((5 * n < 8 * k) ∨ (8 * k < 1 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p6 : 0 < sn n (3 * ↑n - 8 * ↑k) ↔ ((7 * n < 8 * k) ∨ (8 * k < 3 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q6 : sn n (3 * ↑n - 8 * ↑k) < 0 ↔ ((3 * n < 8 * k ∧ 8 * k < 7 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  simp only [p0, q0, p1, q1, p2, q2, p3, q3, p4, q4, p5, q5, p6, q6]
  clear p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 p5 q5 p6 q6 p q
  exact core2 n (8 * k) (8 * l) k l _ _ (by lia) (by lia) Iff.rfl Iff.rfl (by lia) (by lia)

def core3 (n k l K L : ℕ) (hK : K = ng n k) (hL : L = ng n l) (hk : k < n) (hl : l < n) (hn : 0 < n) (A B : Prop)
    (hA : A ↔ (8 * l + 6 * n < 8 * k ∨ 8 * k < 8 * l + 2 * n ∧ 8 * l < 8 * k + 2 * n ∨ 8 * k + 6 * n < 8 * l))
    (hB : B ↔ (8 * k < 8 * l + 6 * n ∧ 8 * l + 2 * n < 8 * k ∨ 8 * k + 2 * n < 8 * l ∧ 8 * l < 8 * k + 6 * n)) :
    (B ∧ (8 * l < 3 * n ∨ 7 * n < 8 * l) ∧ (8 * k < 1 * n ∨ 5 * n < 8 * k) ∨
        A ∧ (3 * n < 8 * l ∧ 8 * l < 7 * n) ∧ 1 * n < 8 * k ∧ 8 * k < 5 * n) ∧
      ((8 * k = 3 * n → 4 * n < 8 * l ∧ B ∨ (0 < l ∧ 8 * l < 4 * n) ∧ A) ∧
          (8 * k = 4 * n → (8 * l < 1 * n ∨ 5 * n < 8 * l) ∧ B ∨ (1 * n < 8 * l ∧ 8 * l < 5 * n) ∧ A)) ∧
        (8 * l = 4 * n → (7 * n < 8 * k ∨ 8 * k < 3 * n) ∧ B ∨ (3 * n < 8 * k ∧ 8 * k < 7 * n) ∧ A) ∧
          (8 * l = 5 * n → (0 < k ∧ 8 * k < 4 * n) ∧ B ∨ 4 * n < 8 * k ∧ A) ↔ h1 n K L := by
  have c := core1 n (8 * K) (8 * L) K L A B (by subst hK; unfold ng; split_ifs <;> omega) (by subst hL; unfold ng; split_ifs <;> omega) hn
    (by rw [hA]; subst hK hL; unfold ng; split_ifs <;> omega) (by rw [hB]; subst hK hL; unfold ng; split_ifs <;> omega) (by omega) (by omega)
  unfold h1
  rw [← c]
  clear c hA hB
  have e1 : (8 * l < 3 * n ∨ 7 * n < 8 * l) ↔ (8 * L < 1 * n ∨ 5 * n < 8 * L) := by subst hL; unfold ng; split_ifs <;> omega
  have e2 : (8 * k < 1 * n ∨ 5 * n < 8 * k) ↔ (8 * K < 3 * n ∨ 7 * n < 8 * K) := by subst hK; unfold ng; split_ifs <;> omega
  have e3 : (3 * n < 8 * l ∧ 8 * l < 7 * n) ↔ (1 * n < 8 * L ∧ 8 * L < 5 * n) := by subst hL; unfold ng; split_ifs <;> omega
  have e4 : (1 * n < 8 * k ∧ 8 * k < 5 * n) ↔ (3 * n < 8 * K ∧ 8 * K < 7 * n) := by subst hK; unfold ng; split_ifs <;> omega
  have e5 : (8 * k = 3 * n) ↔ (8 * K = 5 * n) := by subst hK; unfold ng; split_ifs <;> omega
  have e6 : (8 * k = 4 * n) ↔ (8 * K = 4 * n) := by subst hK; unfold ng; split_ifs <;> omega
  have e7 : (8 * l = 4 * n) ↔ (8 * L = 4 * n) := by subst hL; unfold ng; split_ifs <;> omega
  have e8 : (8 * l = 5 * n) ↔ (8 * L = 3 * n) := by subst hL; unfold ng; split_ifs <;> omega
  have e9 : (4 * n < 8 * l) ↔ (0 < L ∧ 8 * L < 4 * n) := by subst hL; unfold ng; split_ifs <;> omega
  have e10 : (0 < l ∧ 8 * l < 4 * n) ↔ (4 * n < 8 * L) := by subst hL; unfold ng; split_ifs <;> omega
  have e11 : (8 * l < 1 * n ∨ 5 * n < 8 * l) ↔ (8 * L < 3 * n ∨ 7 * n < 8 * L) := by subst hL; unfold ng; split_ifs <;> omega
  have e12 : (1 * n < 8 * l ∧ 8 * l < 5 * n) ↔ (3 * n < 8 * L ∧ 8 * L < 7 * n) := by subst hL; unfold ng; split_ifs <;> omega
  have e13 : (7 * n < 8 * k ∨ 8 * k < 3 * n) ↔ (5 * n < 8 * K ∨ 8 * K < 1 * n) := by subst hK; unfold ng; split_ifs <;> omega
  have e14 : (3 * n < 8 * k ∧ 8 * k < 7 * n) ↔ (1 * n < 8 * K ∧ 8 * K < 5 * n) := by subst hK; unfold ng; split_ifs <;> omega
  have e15 : (0 < k ∧ 8 * k < 4 * n) ↔ (4 * n < 8 * K) := by subst hK; unfold ng; split_ifs <;> omega
  have e16 : (4 * n < 8 * k) ↔ (0 < K ∧ 8 * K < 4 * n) := by subst hK; unfold ng; split_ifs <;> omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16]
  constructor <;> rintro ⟨h, ⟨b1, b2⟩, b3, b4⟩ <;>
    exact ⟨h.symm, ⟨fun e => (b2 e).symm, fun e => (b1 e).symm⟩, fun e => (b4 e).symm, fun e => (b3 e).symm⟩

def hitS3 {n : ℕ} (hn : 0 < n) (k l : ℕ) (hk : k < n) (hl : l < n) : hitS n 3 k l ↔ h3 n k l := by
  simp only [hitS, f4all, h3, ne_eq, not_true_eq_false, false_imp_iff, true_and, 
    show ((3 : Fin 4) + 2).val = 1 from rfl, show ((3 : Fin 4) + 3).val = 2 from rfl, show ((3 : Fin 4) + 1) = 0 from rfl,
    show ((1 : Fin 4) - 3).val = 2 from rfl, show ((2 : Fin 4) - 3).val = 3 from rfl,
    show ((1 : Fin 4)).val = 1 from rfl, show ((2 : Fin 4)).val = 2 from rfl, show ((3 : Fin 4)).val = 3 from rfl,
    show (1 : Fin 4) ≠ 0 from by decide, show (2 : Fin 4) ≠ 0 from by decide, show (3 : Fin 4) ≠ 0 from by decide,
    show (1 : Fin 4) ≠ 3 from by decide, show (2 : Fin 4) ≠ 3 from by decide, show ((3 : Fin 4) + 2) ≠ 0 from by decide,
    show ((3 : Fin 4) + 3) ≠ 0 from by decide, not_false_eq_true, forall_true_left, and_true]
  simp only [mul_sign]
  push_cast
  have p := fun x h h' => sn_pos_iff hn x h h'
  have q := fun x h h' => sn_neg_iff hn x h h'
  have p0 : 0 < sn n (6 * ↑n + 8 * ↑l - 8 * ↑k) ↔ ((8 * k < 8 * l + 6 * n ∧ 8 * l + 2 * n < 8 * k) ∨ (8 * k + 2 * n < 8 * l ∧ 8 * l < 8 * k + 6 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q0 : sn n (6 * ↑n + 8 * ↑l - 8 * ↑k) < 0 ↔ ((8 * l + 6 * n < 8 * k) ∨ (8 * k < 8 * l + 2 * n ∧ 8 * l < 8 * k + 2 * n) ∨ (8 * k + 6 * n < 8 * l)) := by
    rw [show (6 * (n:ℤ) + 8 * ↑l - 8 * ↑k) = (2 * ↑n + 8 * ↑l - 8 * ↑k) + 4 * n by grind, sn_shift hn, neg_lt_zero, p _ (by lia) (by lia)]; lia
  have p1 : 0 < sn n (6 * ↑n + 8 * ↑l - 5 * ↑n) ↔ ((8 * l < 3 * n) ∨ (7 * n < 8 * l)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q1 : sn n (6 * ↑n + 8 * ↑l - 5 * ↑n) < 0 ↔ ((3 * n < 8 * l ∧ 8 * l < 7 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p2 : 0 < sn n (8 * ↑k - 5 * ↑n) ↔ ((8 * k < 1 * n) ∨ (5 * n < 8 * k)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q2 : sn n (8 * ↑k - 5 * ↑n) < 0 ↔ ((1 * n < 8 * k ∧ 8 * k < 5 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p3 : 0 < sn n (6 * ↑n + 8 * ↑l - (6 * ↑n + 4 * ↑n)) ↔ ((4 * n < 8 * l)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q3 : sn n (6 * ↑n + 8 * ↑l - (6 * ↑n + 4 * ↑n)) < 0 ↔ ((0 < l ∧ 8 * l < 4 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p4 : 0 < sn n (6 * ↑n + 8 * ↑l - (6 * ↑n + 5 * ↑n)) ↔ ((8 * l < 1 * n) ∨ (5 * n < 8 * l)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q4 : sn n (6 * ↑n + 8 * ↑l - (6 * ↑n + 5 * ↑n)) < 0 ↔ ((1 * n < 8 * l ∧ 8 * l < 5 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p5 : 0 < sn n (3 * ↑n - 8 * ↑k) ↔ ((7 * n < 8 * k) ∨ (8 * k < 3 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q5 : sn n (3 * ↑n - 8 * ↑k) < 0 ↔ ((3 * n < 8 * k ∧ 8 * k < 7 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p6 : 0 < sn n (4 * ↑n - 8 * ↑k) ↔ ((0 < k ∧ 8 * k < 4 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q6 : sn n (4 * ↑n - 8 * ↑k) < 0 ↔ ((4 * n < 8 * k)) := by
    rw [q _ (by omega) (by omega)]; omega
  simp only [p0, q0, p1, q1, p2, q2, p3, q3, p4, q4, p5, q5, p6, q6]
  clear p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 p5 q5 p6 q6 p q
  exact core3 n k l _ _ rfl rfl hk hl hn _ _ Iff.rfl Iff.rfl
end OMA.Aux338423
namespace OMA.Aux338423
open OMA.S_oeis_a338423

noncomputable def tau (n : ℕ) (d : Fin 4) (k l : ℕ) : ℝ :=
  rr d * sn n (2 * d.val * n + 8 * l - (2 + d.val) * n) / sn n (2 * d.val * n + 8 * l - 8 * k)

def hh (n : ℕ) (d : Fin 4) (k l : ℕ) : Prop := (d = 1 ∧ h1 n k l) ∨ (d = 2 ∧ h2 n k l) ∨ (d = 3 ∧ h3 n k l)

def hh_ne {n : ℕ} {d : Fin 4} {k l : ℕ} (h : hh n d k l) : d ≠ 0 := by
  rcases h with h | h | h <;> rw [h.1] <;> decide

def hh_iff {n : ℕ} (hn : 0 < n) (d : Fin 4) (hd : d ≠ 0) (k l : ℕ) (hk : k < n) (hl : l < n) :
    hh n d k l ↔ hitS n d k l := by
  unfold hh
  fin_cases d
  · exact absurd rfl hd
  · exact (by simp [← hitS1 hn k l hk hl])
  · exact (by simp [← hitS2 hn k l hk hl])
  · exact (by simp [← hitS3 hn k l hk hl])

def hh_s1 {n : ℕ} (hn : 0 < n) {d : Fin 4} {k l : ℕ} (hk : k < n) (hl : l < n) (h : hh n d k l) :
    sn n (2 * d.val * n + 8 * l - 8 * k) ≠ 0 := by
  rw [hh_iff hn d (hh_ne h) k l hk hl] at h
  rcases h.1 with h | h
  · exact h.1.ne'
  · exact h.1.ne

def hit_iff' {n : ℕ} (hn : 0 < n) (d : Fin 4) (hd : d ≠ 0) (k l : Fin n) (t : ℝ) :
    (IntT 0 k t ∧ zf 0 k t ∈ trace d l ∧ cr (direction 0 k) (direction d l) ≠ 0) ↔
    hh n d k.val l.val ∧ t = tau n d k.val l.val := by
  rw [hit_iff hn d hd, ← hh_iff hn d hd _ _ k.2 l.2]
  refine and_congr_right fun h => ?_
  rw [tau, eq_div_iff (hh_s1 hn k.2 l.2 h)]

def no_same {n : ℕ} (hn : 0 < n) (j : Fin 4) (k l : Fin n) (t : ℝ) (h : IntT j k t) (h' : zf j k t ∈ trace j l) : k = l := by
  obtain ⟨u, hu, e⟩ := trace_int h' h.ne
  have e1 : (t : ℂ) * direction j k = u * direction j l := by
    simp only [zf] at e; linear_combination e
  have e2 : t = u := by
    have := congrArg norm e1
    rwa [norm_mul, norm_mul, dir_norm, dir_norm, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg h.1.le, Real.norm_of_nonneg hu.1.le] at this
  rw [← e2] at e1
  have e3 := mul_left_cancel₀ (by exact_mod_cast h.1.ne') e1
  rw [dir_E hn, dir_E hn, E_eq_iff hn] at e3
  obtain ⟨m, hm⟩ := e3
  have := k.2; have := l.2
  have e2 : (k.val : ℤ) - l.val = n * m := by grind
  have hn' : (0:ℤ) < n := by exact_mod_cast hn
  have hm1 : m < 1 := by
    by_contra hc
    have : (n:ℤ) * 1 ≤ n * m := by gcongr; lia
    omega
  have hm2 : -1 < m := by
    by_contra hc
    have : (n:ℤ) * m ≤ n * (-1) := by gcongr; lia
    omega
  have : m = 0 := by lia
  subst this
  exact Fin.ext (by lia)

def PT0 {n : ℕ} (hn : 0 < n) (k : Fin n) (t : ℝ) :
    t ∈ PT 0 k ↔ ∃ d l, l < n ∧ hh n d k.val l ∧ t = tau n d k.val l := by
  constructor
  · rintro ⟨h1, d, l, h2, h3⟩
    by_cases hd : d = 0
    · subst hd
      have := no_same hn 0 k l t h1 h2
      subst this
      exact absurd (by simp only [cr]; grind) h3
    · have := (hit_iff' hn d hd k l t).1 ⟨h1, h2, h3⟩
      exact ⟨d, l.val, l.2, this⟩
  · rintro ⟨d, l, hl, h⟩
    have := (hit_iff' hn d (hh_ne h.1) k ⟨l, hl⟩ t).2 h
    exact ⟨this.1, d, ⟨l, hl⟩, this.2⟩

def tau_inj {n : ℕ} (hn : 0 < n) (d : Fin 4) (k : Fin n) (l l' : ℕ) (hl : l < n) (hl' : l' < n)
    (h : hh n d k.val l) (h' : hh n d k.val l') (e : tau n d k.val l = tau n d k.val l') : l = l' := by
  have a := (hit_iff' hn d (hh_ne h) k ⟨l, hl⟩ _).2 ⟨h, rfl⟩
  have b := (hit_iff' hn d (hh_ne h) k ⟨l', hl'⟩ _).2 ⟨h', e⟩
  obtain ⟨u, hu, e1⟩ := trace_int a.2.1 a.1.ne
  have := no_same hn d ⟨l, hl⟩ ⟨l', hl'⟩ u hu (e1 ▸ b.2.1)
  exact congrArg Fin.val this

/-- concurrency, rays k0 k1 k2 of sources 0 1 2 -/
def DD (n : ℕ) (k0 k1 k2 : ℕ) : Prop :=
  sn n (8 * (k0 + k2 - k1) + n) + sn n (8 * (k0 + k2 - k1) - n) =
    sn n (8 * (k0 - k1 - k2) + n) + sn n (8 * (k2 - k1 - k0) - n)

section trig

noncomputable def th (n : ℕ) (k : ℕ) : ℝ := Real.pi * (8 * k) / (4 * n)

def v1 : (((1 : Fin 4).val : ℕ) : ℤ) = 1 := rfl
def v2 : (((2 : Fin 4).val : ℕ) : ℤ) = 2 := rfl
def v3 : (((3 : Fin 4).val : ℕ) : ℤ) = 3 := rfl
def DD_iff {n : ℕ} (hn : 0 < n) (k l m : ℕ) : DD n k l m ↔
    Real.sin (th n k + th n m - th n l) + Real.sin (th n l) * (Real.cos (th n k - th n m) - Real.sin (th n k - th n m)) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e1 : sn n (8 * (k + m - l) + n) = Real.sin ((th n k + th n m - th n l) + Real.pi / 4) := by
    rw [sn, th, th, th]; congr 1; push_cast; field_simp; try grind
  have e2 : sn n (8 * (k + m - l) - n) = Real.sin ((th n k + th n m - th n l) - Real.pi / 4) := by
    rw [sn, th, th, th]; congr 1; push_cast; field_simp; try grind
  have e3 : sn n (8 * (k - l - m) + n) = Real.sin ((th n k - th n m + Real.pi / 4) - th n l) := by
    rw [sn, th, th, th]; congr 1; push_cast; field_simp; try grind
  have e4 : sn n (8 * (m - l - k) - n) = Real.sin (-(th n k - th n m + Real.pi / 4) - th n l) := by
    rw [sn, th, th, th]; congr 1; push_cast; field_simp; try grind
  rw [DD, e1, e2, e3, e4]
  simp only [Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 : √2 ≠ 0 := by positivity
  rw [← sub_eq_zero]
  constructor
  · intro h
    apply mul_left_cancel₀ h2
    linear_combination h
  · intro h
    linear_combination √2 * h

def T12 {n : ℕ} (hn : 0 < n) (k l m : ℕ) (a : sn n (2 * (1 : Fin 4).val * n + 8 * l - 8 * k) ≠ 0) (b : sn n (2 * (2 : Fin 4).val * n + 8 * m - 8 * k) ≠ 0) :
    tau n 1 k l = tau n 2 k m ↔ DD n k l m := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [DD_iff hn, tau, tau, div_eq_div_iff a b]
  have e1 : sn n (2 * (1 : Fin 4).val * n + 8 * l - 8 * k) = Real.cos (th n l - th n k) := by
    rw [← Real.sin_add_pi_div_two, sn, th, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  have e2 : sn n (2 * (2 : Fin 4).val * n + 8 * m - 8 * k) = - Real.sin (th n m - th n k) := by
    rw [← Real.sin_add_pi, sn, th, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  have e3 : sn n (2 * (1 : Fin 4).val * n + 8 * l - (2 + (1 : Fin 4).val) * n) = Real.sin (th n l - Real.pi / 4) := by
    rw [sn, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  have e4 : sn n (2 * (2 : Fin 4).val * n + 8 * m - (2 + (2 : Fin 4).val) * n) = Real.sin (th n m) := by
    rw [sn, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  rw [e1, e2, e3, e4, show rr 1 = √2 from rfl, show rr 2 = 2 from rfl, ← sub_eq_zero]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  generalize Real.sin (th n k) = sk
  generalize Real.cos (th n k) = ck
  generalize Real.sin (th n l) = sl
  generalize Real.cos (th n l) = cl
  generalize Real.sin (th n m) = sm
  generalize Real.cos (th n m) = cm
  constructor <;> intro h
  · linear_combination -h - (sl - cl) * (sm * ck - cm * sk) / 2 * h2
  · linear_combination -h - (sl - cl) * (sm * ck - cm * sk) / 2 * h2

def T13 {n : ℕ} (hn : 0 < n) (k l p : ℕ) (a : sn n (2 * (1 : Fin 4).val * n + 8 * l - 8 * k) ≠ 0) (b : sn n (2 * (3 : Fin 4).val * n + 8 * p - 8 * k) ≠ 0) :
    tau n 1 k l = tau n 3 k p ↔ DD n p k l := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [DD_iff hn, tau, tau, div_eq_div_iff a b]
  have e1 : sn n (2 * (1 : Fin 4).val * n + 8 * l - 8 * k) = Real.cos (th n l - th n k) := by
    rw [← Real.sin_add_pi_div_two, sn, th, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  have e2 : sn n (2 * (3 : Fin 4).val * n + 8 * p - 8 * k) = - Real.cos (th n p - th n k) := by
    rw [← Real.sin_add_pi_div_two, ← Real.sin_add_pi, sn, th, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  have e3 : sn n (2 * (1 : Fin 4).val * n + 8 * l - (2 + (1 : Fin 4).val) * n) = Real.sin (th n l - Real.pi / 4) := by
    rw [sn, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  have e4 : sn n (2 * (3 : Fin 4).val * n + 8 * p - (2 + (3 : Fin 4).val) * n) = Real.sin (th n p + Real.pi / 4) := by
    rw [sn, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  rw [e1, e2, e3, e4, show rr 1 = √2 from rfl, show rr 3 = √2 from rfl, ← sub_eq_zero]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  generalize Real.sin (th n k) = sk
  generalize Real.cos (th n k) = ck
  generalize Real.sin (th n l) = sl
  generalize Real.cos (th n l) = cl
  generalize Real.sin (th n p) = sp
  generalize Real.cos (th n p) = cp
  constructor <;> intro h
  · linear_combination -h - ((sl - cl) * (cp * ck + sp * sk) + (sp + cp) * (cl * ck + sl * sk)) / 2 * h2
  · linear_combination -h - ((sl - cl) * (cp * ck + sp * sk) + (sp + cp) * (cl * ck + sl * sk)) / 2 * h2

def T23 {n : ℕ} (hn : 0 < n) (k m p : ℕ) (a : sn n (2 * (2 : Fin 4).val * n + 8 * m - 8 * k) ≠ 0) (b : sn n (2 * (3 : Fin 4).val * n + 8 * p - 8 * k) ≠ 0) :
    tau n 2 k m = tau n 3 k p ↔ DD n m p k := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [DD_iff hn, tau, tau, div_eq_div_iff a b]
  have e1 : sn n (2 * (2 : Fin 4).val * n + 8 * m - 8 * k) = - Real.sin (th n m - th n k) := by
    rw [← Real.sin_add_pi, sn, th, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  have e2 : sn n (2 * (3 : Fin 4).val * n + 8 * p - 8 * k) = - Real.cos (th n p - th n k) := by
    rw [← Real.sin_add_pi_div_two, ← Real.sin_add_pi, sn, th, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  have e3 : sn n (2 * (2 : Fin 4).val * n + 8 * m - (2 + (2 : Fin 4).val) * n) = Real.sin (th n m) := by
    rw [sn, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  have e4 : sn n (2 * (3 : Fin 4).val * n + 8 * p - (2 + (3 : Fin 4).val) * n) = Real.sin (th n p + Real.pi / 4) := by
    rw [sn, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  rw [e1, e2, e3, e4, show rr 2 = 2 from rfl, show rr 3 = √2 from rfl, ← sub_eq_zero]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  generalize Real.sin (th n k) = sk
  generalize Real.cos (th n k) = ck
  generalize Real.sin (th n m) = sm
  generalize Real.cos (th n m) = cm
  generalize Real.sin (th n p) = sp
  generalize Real.cos (th n p) = cp
  constructor <;> intro h
  · linear_combination -h + ((sp + cp) * (sm * ck - cm * sk)) / 2 * h2
  · linear_combination -h + ((sp + cp) * (sm * ck - cm * sk)) / 2 * h2
end trig

open Classical in
def card3 {α : Type} (H1 H2 H3 : Finset α) (f1 f2 f3 : α → ℝ) (i1 : Set.InjOn f1 H1) (i2 : Set.InjOn f2 H2) (i3 : Set.InjOn f3 H3) :
    (H1.image f1 ∪ H3.image f3 ∪ H2.image f2).card + ((H1 ×ˢ H3).filter (fun x => f1 x.1 = f3 x.2)).card
      + (H2.filter (fun m => (∃ l ∈ H1, f1 l = f2 m) ∨ ∃ p ∈ H3, f2 m = f3 p)).card = H1.card + H2.card + H3.card := by
  have a1 := Finset.card_union_add_card_inter (H1.image f1) (H3.image f3)
  have a2 := Finset.card_union_add_card_inter (H1.image f1 ∪ H3.image f3) (H2.image f2)
  have b1 := Finset.card_image_of_injOn i1
  have b2 := Finset.card_image_of_injOn i2
  have b3 := Finset.card_image_of_injOn i3
  have c1 : (H1.image f1 ∩ H3.image f3).card = ((H1 ×ˢ H3).filter (fun x => f1 x.1 = f3 x.2)).card := by
    have : H1.image f1 ∩ H3.image f3 = ((H1 ×ˢ H3).filter (fun x => f1 x.1 = f3 x.2)).image (fun x => f1 x.1) := by
      ext t
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, e⟩⟩; exact ⟨a, b, ⟨⟨ha, hb⟩, e.symm⟩, rfl⟩
      · rintro ⟨a, b, ⟨⟨ha, hb⟩, e⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, e.symm⟩⟩
    rw [this, Finset.card_image_of_injOn]
    rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at h h' e
    have e1 := i1 h.1.1 h'.1.1 e
    have e2 := i3 h.1.2 h'.1.2 (by rw [← h.2, ← h'.2, e])
    rw [e1, e2]
  have c2 : ((H1.image f1 ∪ H3.image f3) ∩ H2.image f2).card =
      (H2.filter (fun m => (∃ l ∈ H1, f1 l = f2 m) ∨ ∃ p ∈ H3, f2 m = f3 p)).card := by
    have : (H1.image f1 ∪ H3.image f3) ∩ H2.image f2 =
        (H2.filter (fun m => (∃ l ∈ H1, f1 l = f2 m) ∨ ∃ p ∈ H3, f2 m = f3 p)).image f2 := by
      ext t
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨a, ha, e⟩ | ⟨a, ha, e⟩, ⟨b, hb, rfl⟩⟩
        · exact ⟨b, ⟨hb, Or.inl ⟨a, ha, e⟩⟩, rfl⟩
        · exact ⟨b, ⟨hb, Or.inr ⟨a, ha, e.symm⟩⟩, rfl⟩
      · rintro ⟨b, ⟨hb, ⟨a, ha, e⟩ | ⟨a, ha, e⟩⟩, rfl⟩
        · exact ⟨Or.inl ⟨a, ha, e⟩, ⟨b, hb, rfl⟩⟩
        · exact ⟨Or.inr ⟨a, ha, e.symm⟩, ⟨b, hb, rfl⟩⟩
    rw [this, Finset.card_image_of_injOn]
    exact i2.mono (fun x hx => by simp at hx ⊢; exact hx.1)
  lia

open Classical in
noncomputable def X13 (n k : ℕ) : Finset (ℕ × ℕ) :=
  (((Finset.range n).filter (h1 n k)) ×ˢ ((Finset.range n).filter (h3 n k))).filter (fun x => DD n x.2 k x.1)
open Classical in
noncomputable def U2 (n k : ℕ) : Finset ℕ :=
  ((Finset.range n).filter (h2 n k)).filter (fun m => (∃ l ∈ (Finset.range n).filter (h1 n k), DD n k l m) ∨
    ∃ p ∈ (Finset.range n).filter (h3 n k), DD n m p k)

noncomputable def PP (n k : ℕ) : Finset ℝ :=
  ((Finset.range n).filter (h1 n k)).image (tau n 1 k) ∪ ((Finset.range n).filter (h3 n k)).image (tau n 3 k) ∪
    ((Finset.range n).filter (h2 n k)).image (tau n 2 k)

def PP_PT {n : ℕ} (hn : 0 < n) (k : Fin n) : (PP n k.val : Set ℝ) = PT 0 k := by
  ext t
  rw [PT0 hn]
  simp only [PP, Finset.coe_union, Finset.coe_image, Finset.coe_filter, Finset.mem_range, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ((⟨l, ⟨h, h'⟩, rfl⟩ | ⟨l, ⟨h, h'⟩, rfl⟩) | ⟨l, ⟨h, h'⟩, rfl⟩)
    · exact ⟨1, l, h, Or.inl ⟨rfl, h'⟩, rfl⟩
    · exact ⟨3, l, h, Or.inr (Or.inr ⟨rfl, h'⟩), rfl⟩
    · exact ⟨2, l, h, Or.inr (Or.inl ⟨rfl, h'⟩), rfl⟩
  · rintro ⟨d, l, hl, (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩), rfl⟩
    · exact Or.inl (Or.inl ⟨l, ⟨hl, h⟩, rfl⟩)
    · exact Or.inr ⟨l, ⟨hl, h⟩, rfl⟩
    · exact Or.inl (Or.inr ⟨l, ⟨hl, h⟩, rfl⟩)

open Classical in
def PP_card {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k < n) : (PP n k).card + (X13 n k).card + (U2 n k).card =
    ((Finset.range n).filter (h1 n k)).card + ((Finset.range n).filter (h2 n k)).card + ((Finset.range n).filter (h3 n k)).card := by
  have w1 : ∀ l, h1 n k l → hh n 1 k l := fun l h => Or.inl ⟨rfl, h⟩
  have w2 : ∀ l, h2 n k l → hh n 2 k l := fun l h => Or.inr (Or.inl ⟨rfl, h⟩)
  have w3 : ∀ l, h3 n k l → hh n 3 k l := fun l h => Or.inr (Or.inr ⟨rfl, h⟩)
  have := card3 ((Finset.range n).filter (h1 n k)) ((Finset.range n).filter (h2 n k)) ((Finset.range n).filter (h3 n k))
    (tau n 1 k) (tau n 2 k) (tau n 3 k)
    (by
      intro a ha b hb e
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
      exact tau_inj hn 1 ⟨k, hk⟩ a b ha.1 hb.1 (w1 _ ha.2) (w1 _ hb.2) e)
    (by
      intro a ha b hb e
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
      exact tau_inj hn 2 ⟨k, hk⟩ a b ha.1 hb.1 (w2 _ ha.2) (w2 _ hb.2) e)
    (by
      intro a ha b hb e
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
      exact tau_inj hn 3 ⟨k, hk⟩ a b ha.1 hb.1 (w3 _ ha.2) (w3 _ hb.2) e)
  rw [← this]
  unfold PP X13 U2
  congr 1
  · congr 1
    congr 1
    apply Finset.filter_congr
    rintro ⟨l, p⟩ hx
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hx
    exact (T13 hn k l p (hh_s1 hn hk hx.1.1 (w1 _ hx.1.2)) (hh_s1 hn hk hx.2.1 (w3 _ hx.2.2))).symm
  · congr 1
    apply Finset.filter_congr
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    refine or_congr (exists_congr fun l => and_congr_right fun hl => ?_) (exists_congr fun p => and_congr_right fun hp => ?_)
    · simp only [Finset.mem_filter, Finset.mem_range] at hl
      exact (T12 hn k l m (hh_s1 hn hk hl.1 (w1 _ hl.2)) (hh_s1 hn hk hm.1 (w2 _ hm.2))).symm
    · simp only [Finset.mem_filter, Finset.mem_range] at hp
      exact (T23 hn k m p (hh_s1 hn hk hm.1 (w2 _ hm.2)) (hh_s1 hn hk hp.1 (w3 _ hp.2))).symm
end OMA.Aux338423
