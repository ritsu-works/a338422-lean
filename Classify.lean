/- Derived from lefttosolve2/open-math-agents (Apache-2.0).
   Original statement A338423 by @flash631, proof by @cdev9.
   Modified for A338422. See NOTICE for the file history. -/
import Hits
set_option maxHeartbeats 3000000
namespace OMA.Aux338423

def Fm (n a b c : ℕ) : Prop :=
  (((c = 0 ∨ 2 * c = n) ∨ (8 * a + 7 * n = 8 * b ∨ 8 * a + 3 * n = 8 * b ∨ 8 * a = 8 * b + n ∨ 8 * a = 8 * b + 5 * n)) ∧
    ((a = 0 ∨ 2 * a = n) ∨ (8 * c + 5 * n = 8 * b ∨ 8 * c + n = 8 * b ∨ 8 * c = 8 * b + 3 * n ∨ 8 * c = 8 * b + 7 * n))) ∨
  (((8 * c = n ∨ 8 * c = 5 * n) ∨ (8 * a + 6 * n = 8 * b ∨ 8 * a + 2 * n = 8 * b ∨ 8 * a = 8 * b + 2 * n ∨ 8 * a = 8 * b + 6 * n)) ∧
    ((8 * a = 3 * n ∨ 8 * a = 7 * n) ∨ (8 * c + 6 * n = 8 * b ∨ 8 * c + 2 * n = 8 * b ∨ 8 * c = 8 * b + 2 * n ∨ 8 * c = 8 * b + 6 * n))) ∨
  ((8 * a + 8 * c + 4 * n = 8 * b ∨ 8 * a + 8 * c = 8 * b ∨ 8 * a + 8 * c = 8 * b + 4 * n ∨ 8 * a + 8 * c = 8 * b + 8 * n ∨ 8 * a + 8 * c = 8 * b + 12 * n) ∧
    ((b = 0 ∨ 2 * b = n) ∨ (8 * a + 7 * n = 8 * c ∨ 8 * a + 3 * n = 8 * c ∨ 8 * a = 8 * c + n ∨ 8 * a = 8 * c + 5 * n)))
instance (n a b c : ℕ) : Decidable (Fm n a b c) := by unfold Fm; infer_instance

def SL : List (ℕ × ℕ × ℕ) := [(8, 66, 50), (8, 72, 52), (14, 78, 56), (22, 66, 52), (28, 72, 56), (28, 78, 58), (38, 18, 68), (38, 54, 56), (40, 18, 82), (40, 24, 68), (40, 42, 58), (40, 56, 52), (44, 24, 88), (44, 30, 74), (44, 40, 56), (44, 54, 50), (46, 30, 88), (46, 42, 52), (56, 40, 20), (56, 42, 26), (62, 42, 20), (70, 54, 40), (76, 54, 34), (76, 56, 40)]

def allB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allB n f

def allB_spec {n : ℕ} {f : ℕ → Bool} (h : allB n f = true) : ∀ a < n, f a = true := by
  induction n with
  | zero => intro a ha; lia
  | succ n ih =>
    simp only [allB, Bool.and_eq_true] at h
    intro a ha
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h1 | h1
    · exact ih h.2 a h1
    · rw [h1]; exact h.1

def STab : ℕ := 0x54442de84f08710d65ca0a3155011bc0f46f500c520a9730d61c4f07a042d5100065f319008e13326708c3c788e245cd1c273424623bc7230670cc8e140331997800
def SS (e : ℕ) : ℕ := (STab >>> (11 * e)) % 2048

def ITab : ℕ := 0x2300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d00000000000000000000000000000000000000000000000000000000000000300000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028000000000000000000001e0007c000000000000000000000000000000000000000000000000000000094000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c00000000000024000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000000002100000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0000000000000000000000000000000000000000000000000000000070001800000000000000000000220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000006c00000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def inv (v : ℕ) : ℕ := (ITab >>> (6 * v)) % 64

/-- integer condition to check for one triple -/
def gd1 (x y w a b c : ℕ) : Bool :=
  !(Nat.beq ((a + c + 96) % 96) ((2 * x + b) % 96)) || !(Nat.beq ((a + 12) % 96) ((2 * y + b + c) % 96)) ||
  !(Nat.beq (c % 96) ((2 * w + b + a + 12) % 96)) ||
  (((!(decide (h1 96 a b)) || !(decide (h2 96 a c))) && (!(decide (h1 96 b c)) || !(decide (h3 96 b a))) &&
    (!(decide (h2 96 c a)) || !(decide (h3 96 c b)))) ||
    (decide (Fm 96 a b c) || SL.contains (a, b, c)))
def gd (x y w : ℕ) : Bool :=
  [(x + 90 - w) % 48, (x + 90 - w) % 48 + 48].all fun a => [(96 - y - w) % 48, (96 - y - w) % 48 + 48].all fun b =>
    [(x + 54 - y) % 48, (x + 54 - y) % 48 + 48].all fun c => gd1 x y w a b c
def chk (x y : ℕ) : Bool :=
  let w := inv ((SS ((x + 6) % 48) + SS ((x + 42) % 48) + (1489 - SS y)) % 1489)
  Nat.beq w 0 || (gd x y (w - 1) && gd x y ((73 - w) % 48))

def chk1 : allB 12 (fun x => allB 48 (fun y => chk x y)) = true := by decide +kernel
def chk2 : allB 12 (fun x => allB 48 (fun y => chk (x + 12) y)) = true := by decide +kernel
def chk3 : allB 12 (fun x => allB 48 (fun y => chk (x + 24) y)) = true := by decide +kernel
def chk4 : allB 12 (fun x => allB 48 (fun y => chk (x + 36) y)) = true := by decide +kernel
def inv_ok : allB 48 (fun w => Nat.beq (inv (SS w)) (w + 1) || Nat.beq (inv (SS w)) ((24 + 48 - w) % 48 + 1)) = true := by decide +kernel
end OMA.Aux338423
namespace OMA.Aux338423

def mem_allB {n : ℕ} {f : ℕ → Bool} (h : allB n f = true) {a : ℕ} (ha : a < n) : f a = true := allB_spec h a ha

def chk_all (x y : ℕ) (hx : x < 48) (hy : y < 48) : chk x y = true := by
  by_cases h1 : x < 12
  · exact mem_allB (mem_allB chk1 h1) hy
  by_cases h2 : x < 24
  · have := mem_allB (mem_allB chk2 (show x - 12 < 12 by lia)) hy
    rwa [show x - 12 + 12 = x by lia] at this
  by_cases h3 : x < 36
  · have := mem_allB (mem_allB chk3 (show x - 24 < 12 by lia)) hy
    rwa [show x - 24 + 24 = x by lia] at this
  · have := mem_allB (mem_allB chk4 (show x - 36 < 12 by lia)) hy
    rwa [show x - 36 + 36 = x by lia] at this

def gd1_sound {x y w a b c : ℕ} (h : gd1 x y w a b c = true)
    (e1 : (a + c + 96) % 96 = (2 * x + b) % 96) (e2 : (a + 12) % 96 = (2 * y + b + c) % 96)
    (e3 : c % 96 = (2 * w + b + a + 12) % 96)
    (hh : (h1 96 a b ∧ h2 96 a c) ∨ (h1 96 b c ∧ h3 96 b a) ∨ (h2 96 c a ∧ h3 96 c b)) : Fm 96 a b c ∨ (a, b, c) ∈ SL := by
  simp only [gd1, e1, e2, e3, Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.contains_iff_mem, Bool.not_eq_true', decide_eq_false_iff_not] at h
  tauto

def gd_sound {x y w a b c : ℕ} (hx : x < 48) (hy : y < 48) (hw : w < 48) (ha : a < 96) (hb : b < 96) (hc : c < 96)
    (h : gd x y w = true)
    (e1 : (a + c + 96) % 96 = (2 * x + b) % 96) (e2 : (a + 12) % 96 = (2 * y + b + c) % 96)
    (e3 : c % 96 = (2 * w + b + a + 12) % 96)
    (hh : (h1 96 a b ∧ h2 96 a c) ∨ (h1 96 b c ∧ h3 96 b a) ∨ (h2 96 c a ∧ h3 96 c b)) : Fm 96 a b c ∨ (a, b, c) ∈ SL := by
  have ka : a ∈ [(x + 90 - w) % 48, (x + 90 - w) % 48 + 48] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; clear e2 h hh hb hy; lia
  have kb : b ∈ [(96 - y - w) % 48, (96 - y - w) % 48 + 48] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; clear e1 h hh ha hx ka; lia
  have kc : c ∈ [(x + 54 - y) % 48, (x + 54 - y) % 48 + 48] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; clear e3 h hh hw ka kb; lia
  unfold gd at h
  rw [List.all_eq_true] at h
  have h := h a ka
  rw [List.all_eq_true] at h
  have h := h b kb
  rw [List.all_eq_true] at h
  exact gd1_sound (h c kc) e1 e2 e3 hh

def SS_lt : allB 48 (fun e => Nat.blt (SS e) 1489) = true := by decide +kernel

def chk_sound {x y w a b c : ℕ} (hx : x < 48) (hy : y < 48) (hw : w < 48) (ha : a < 96) (hb : b < 96) (hc : c < 96)
    (hm : (SS ((x + 6) % 48) + SS ((x + 42) % 48)) % 1489 = (SS y + SS w) % 1489)
    (e1 : (a + c + 96) % 96 = (2 * x + b) % 96) (e2 : (a + 12) % 96 = (2 * y + b + c) % 96)
    (e3 : c % 96 = (2 * w + b + a + 12) % 96)
    (hh : (h1 96 a b ∧ h2 96 a c) ∨ (h1 96 b c ∧ h3 96 b a) ∨ (h2 96 c a ∧ h3 96 c b)) : Fm 96 a b c ∨ (a, b, c) ∈ SL := by
  have h := chk_all x y hx hy
  have l1 := mem_allB SS_lt hy
  have l2 := mem_allB SS_lt hw
  simp only [Nat.blt_eq] at l1 l2
  have hv : (SS ((x + 6) % 48) + SS ((x + 42) % 48) + (1489 - SS y)) % 1489 = SS w := by lia
  simp only [chk, hv, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  have hi := mem_allB inv_ok hw
  simp only [Bool.or_eq_true, Nat.beq_eq] at hi
  have : gd x y w = true := by
    rcases hi with hi | hi <;> rw [hi] at h
    · rcases h with h | h
      · lia
      · have := h.1; rwa [Nat.add_sub_cancel] at this
    · rcases h with h | h
      · lia
      · have := h.2
        rwa [show (73 - ((24 + 48 - w) % 48 + 1)) % 48 = w by lia] at this
  exact gd_sound hx hy hw ha hb hc this e1 e2 e3 hh

def pw_ne : allB 48 (fun l => Nat.beq l 0 || !(Nat.beq (168 ^ l % 1489) (1 % 1489))) = true := by decide +kernel

open Polynomial in
def modp {ω : ℂ} (hω : IsPrimitiveRoot ω 48) (P : ℤ[X]) (h : aeval ω P = 0) :
    eval₂ (Int.castRingHom (ZMod 1489)) (168 : ZMod 1489) P = 0 := by
  have h1 : minpoly ℤ ω ∣ P := minpoly.isIntegrallyClosed_dvd (hω.isIntegral (by norm_num)) h
  rw [← cyclotomic_eq_minpoly hω (by norm_num)] at h1
  obtain ⟨Q, rfl⟩ := h1
  rw [eval₂_mul]
  have : eval₂ (Int.castRingHom (ZMod 1489)) (168 : ZMod 1489) (cyclotomic 48 ℤ) = 0 := by
    rw [← eval_map, map_cyclotomic_int]
    have : Fact (Nat.Prime 1489) := ⟨by norm_num⟩
    have hp : IsPrimitiveRoot (168 : ZMod 1489) 48 := by
      refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) ?_ ?_
      · have : ((168 ^ 48 : ℕ) : ZMod 1489) = ((1 : ℕ) : ZMod 1489) := by
          rw [ZMod.natCast_eq_natCast_iff]; decide +kernel
        simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using this
      · intro l h1 h2 h3
        have h4 : ((168 ^ l : ℕ) : ZMod 1489) = ((1 : ℕ) : ZMod 1489) := by push_cast; exact h3
        rw [ZMod.natCast_eq_natCast_iff] at h4
        have := mem_allB pw_ne h2
        simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true', ← Bool.not_eq_true] at this
        rcases this with h5 | h5
        · lia
        · exact h5 h4
    exact hp.isRoot_cyclotomic (by norm_num)
  rw [this, zero_mul]

def SS_nat : allB 48 (fun e => Nat.beq ((SS e + 168 ^ (48 - e)) % 1489) (168 ^ e % 1489)) = true := by decide +kernel
def SS_val (e : ℕ) (he : e < 48) : ((SS e : ℕ) : ZMod 1489) = 168 ^ e - 168 ^ (48 - e) := by
  have := mem_allB SS_nat he
  simp only [Nat.beq_eq] at this
  have h5 : ((SS e + 168 ^ (48 - e) : ℕ) : ZMod 1489) = ((168 ^ e : ℕ) : ZMod 1489) := by
    rw [ZMod.natCast_eq_natCast_iff]; exact this
  push_cast at h5
  linear_combination h5

def modp' {ω : ℂ} (hω : IsPrimitiveRoot ω 48) {e1 e2 e3 e4 : ℕ} (h1 : e1 < 48) (h2 : e2 < 48) (h3 : e3 < 48) (h4 : e4 < 48)
    (h : (ω ^ e1 - ω ^ (48 - e1)) + (ω ^ e2 - ω ^ (48 - e2)) = (ω ^ e3 - ω ^ (48 - e3)) + (ω ^ e4 - ω ^ (48 - e4))) :
    (SS e1 + SS e2) % 1489 = (SS e3 + SS e4) % 1489 := by
  have := modp hω (Polynomial.X ^ e1 - Polynomial.X ^ (48 - e1) + (Polynomial.X ^ e2 - Polynomial.X ^ (48 - e2)) -
    (Polynomial.X ^ e3 - Polynomial.X ^ (48 - e3)) - (Polynomial.X ^ e4 - Polynomial.X ^ (48 - e4))) (by
      simp only [map_sub, map_add, map_pow, Polynomial.aeval_X]; linear_combination h)
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X] at this
  rw [← SS_val e1 h1, ← SS_val e2 h2, ← SS_val e3 h3, ← SS_val e4 h4] at this
  have h5 : ((SS e1 + SS e2 : ℕ) : ZMod 1489) = ((SS e3 + SS e4 : ℕ) : ZMod 1489) := by
    push_cast; linear_combination this
  rwa [ZMod.natCast_eq_natCast_iff] at h5

end OMA.Aux338423
namespace OMA.Aux338423

/-- conjugation -/
def conj_zero {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {ι : Type} (s : Finset ι)
    (c E : ι → ℤ) (h : ∑ i ∈ s, (c i : ℂ) * ζ ^ (E i) = 0) (t : ℤ) (ht : IsCoprime t (m : ℤ)) :
    ∑ i ∈ s, (c i : ℂ) * ζ ^ (t * E i) = 0 := by
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  set t' : ℕ := (t % m).toNat with ht'
  have ht'e : (t' : ℤ) = t % m := Int.toNat_of_nonneg (Int.emod_nonneg _ hm0)
  have hcop : Nat.Coprime t' m := by
    rw [← Nat.isCoprime_iff_coprime, ht'e]
    have : t % m = t + m * (-(t / m)) := by have := Int.emod_add_mul_ediv t m; linarith
    rw [this]
    exact (IsCoprime.add_mul_left_left ht _)
  have hz : ∀ (a : ℤ), ζ ^ a = ζ ^ ((a % m).toNat) := by
    intro a
    have h1 : ((a % m).toNat : ℤ) = a % m := Int.toNat_of_nonneg (Int.emod_nonneg _ hm0)
    rw [← zpow_natCast, h1]
    have h2 : a = a % m + m * (a / m) := (Int.emod_add_mul_ediv a m).symm
    conv_lhs => rw [h2]
    rw [zpow_add₀ (hζ.ne_zero hm.ne'), zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, mul_one]
  let P : Polynomial ℤ := ∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ ((E i % m).toNat)
  have hP : ∀ z : ℂ, Polynomial.aeval z P = ∑ i ∈ s, (c i : ℂ) * z ^ ((E i % m).toNat) := by
    intro z; simp [P, map_sum]
  have h0 : Polynomial.aeval ζ P = 0 := by
    rw [hP, ← h]; exact Finset.sum_congr rfl fun i _ => by rw [hz (E i)]
  have hdvd : minpoly ℤ ζ ∣ P := minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hm) h0
  rw [hζ.minpoly_eq_pow_coprime hcop] at hdvd
  obtain ⟨Q, hQ⟩ := hdvd
  have h1 : Polynomial.aeval (ζ ^ t') P = 0 := by rw [hQ, map_mul, minpoly.aeval, zero_mul]
  rw [hP] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← pow_mul, hz, ← zpow_natCast, ← zpow_natCast ζ (t' * _)]
  have e1 : ((t * E i % m).toNat : ℤ) = t * E i % m := Int.toNat_of_nonneg (Int.emod_nonneg _ hm0)
  have e2 : ((E i % m).toNat : ℤ) = E i % m := Int.toNat_of_nonneg (Int.emod_nonneg _ hm0)
  rw [e1]; push_cast; rw [e2, ht'e]
  have e3 : (t * E i % m) = (t % m * (E i % m)) % m := by rw [Int.mul_emod]
  rw [e3]
  have h2 := (Int.emod_add_mul_ediv (t % m * (E i % m)) m)
  conv_rhs => rw [← h2]
  rw [zpow_add₀ (hζ.ne_zero hm.ne'), zpow_mul, zpow_natCast ζ m, hζ.pow_eq_one, one_zpow, mul_one]

def gsum {q : ℕ} (_hq : 0 < q) {η : ℂ} (hη : IsPrimitiveRoot η q) (E : ℤ) :
    ∑ j ∈ Finset.range q, η ^ ((j : ℤ) * E) = if (q : ℤ) ∣ E then (q : ℂ) else 0 := by
  have : ∀ j : ℕ, η ^ ((j : ℤ) * E) = (η ^ E) ^ j := by
    intro j; rw [mul_comm, zpow_mul, zpow_natCast]
  simp only [this]
  split_ifs with h
  · rw [(hη.zpow_eq_one_iff_dvd E).2 h]; simp
  · have h1 : η ^ E ≠ 1 := fun h' => h ((hη.zpow_eq_one_iff_dvd E).1 h')
    rw [geom_sum_eq h1]
    have : (η ^ E) ^ q = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hη.pow_eq_one, one_zpow]
    rw [this]; simp


/-- class sum -/
noncomputable def G (q : ℕ) (ζ : ℂ) (X Y W h r : ℤ) : ℂ :=
  let g : ℤ → ℂ := fun e => if (q : ℤ) ∣ e - r then ζ ^ e else 0
  g (X + h) - g (-X - h) + g (X - h) - g (-X + h) - g Y + g (-Y) - g W + g (-W)

noncomputable def FF (ζ : ℂ) (X Y W h t : ℤ) : ℂ :=
  let g : ℤ → ℂ := fun e => ζ ^ (t * e)
  g (X + h) - g (-X - h) + g (X - h) - g (-X + h) - g Y + g (-Y) - g W + g (-W)

def FF_zero {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (X Y W h : ℤ)
    (hF : FF ζ X Y W h 1 = 0) (t : ℤ) (ht : IsCoprime t (m : ℤ)) : FF ζ X Y W h t = 0 := by
  have := conj_zero hm hζ (Finset.univ : Finset (Fin 8)) ![1, -1, 1, -1, -1, 1, -1, 1]
    ![X + h, -X - h, X - h, -X + h, Y, -Y, W, -W] (by
      rw [← hF, Fin.sum_univ_eight]; simp [FF]; ring) t ht
  rw [← this, Fin.sum_univ_eight]; simp [FF]; ring

def G_id {q k : ℕ} (hq : 0 < q) (hk : 0 < k) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q * k))
    (X Y W h r : ℤ) :
    ∑ j ∈ Finset.range q, (ζ ^ k) ^ (-(j : ℤ) * r) * FF ζ X Y W h (1 + j * k)
      = q * G q ζ X Y W h r := by
  have hη : IsPrimitiveRoot (ζ ^ k) q := hζ.pow (by positivity) (by ring)
  have hz : ζ ≠ 0 := hζ.ne_zero (by positivity)
  have key : ∀ e : ℤ, ∑ j ∈ Finset.range q, (ζ ^ k) ^ (-(j : ℤ) * r) * ζ ^ ((1 + (j : ℤ) * k) * e)
      = q * (if (q : ℤ) ∣ e - r then ζ ^ e else 0) := by
    intro e
    have : ∀ j : ℕ, (ζ ^ k) ^ (-(j : ℤ) * r) * ζ ^ ((1 + (j : ℤ) * k) * e)
        = ζ ^ e * (ζ ^ k) ^ ((j : ℤ) * (e - r)) := by
      intro j
      rw [← zpow_natCast ζ k, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hz, ← zpow_add₀ hz]
      congr 1; ring
    simp only [this]
    rw [← Finset.mul_sum, gsum hq hη]
    split_ifs <;> ring
  have dist : ∀ A a b c d e f g i : ℂ, A * (a - b + c - d - e + f - g + i)
      = A * a - A * b + A * c - A * d - A * e + A * f - A * g + A * i := by intros; ring
  simp only [FF, G, dist, Finset.sum_add_distrib, Finset.sum_sub_distrib, key]

def unit_pair {P Q A B : ℂ} (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    (h : P + Q = A + B) (h0 : P + Q ≠ 0) : A = P ∨ A = Q := by
  have inv : ∀ z : ℂ, ‖z‖ = 1 → starRingEnd ℂ z = z⁻¹ := fun z hz => by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
  have nz : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 0 := fun z hz h => by rw [h] at hz; simp at hz
  have h1 := congrArg (starRingEnd ℂ) h
  rw [map_add, map_add, inv P hP, inv Q hQ, inv A hA, inv B hB] at h1
  have := nz P hP; have := nz Q hQ; have := nz A hA; have := nz B hB
  have h2 : (P + Q) * (A * B) = (P + Q) * (P * Q) := by
    field_simp at h1
    linear_combination h1 - P * Q * h
  have h3 := mul_left_cancel₀ h0 h2
  have h4 : (A - P) * (A - Q) = 0 := by linear_combination -h3 - A * h
  rcases mul_eq_zero.1 h4 with h | h
  · left; linear_combination h
  · right; linear_combination h

/-- odd part -/
noncomputable def I (ζ : ℂ) (e : ℤ) : ℂ := ζ ^ e - ζ ^ (-e)

def FF_one (ζ : ℂ) (X Y W h : ℤ) :
    FF ζ X Y W h 1 = I ζ (X + h) + I ζ (X - h) - I ζ Y - I ζ W := by
  simp only [FF, I, one_mul]
  rw [show -(X + h) = -X - h by ring, show -(X - h) = -X + h by ring]; ring

section

def zne {h : ℕ} (hh : 0 < h) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (8 * h)) : ζ ≠ 0 := hζ.ne_zero (by positivity)

def nrm {h : ℕ} (hh : 0 < h) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (8 * h)) (e : ℤ) : ‖ζ ^ e‖ = 1 := by
  rw [norm_zpow, hζ.norm'_eq_one (by positivity), one_zpow]

def om4 {h : ℕ} (hh : 0 < h) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (8 * h)) : ζ ^ (4 * (h : ℤ)) = -1 := by
  have h1 : (ζ ^ (4 * (h : ℤ))) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, hζ.zpow_eq_one_iff_dvd]; exact ⟨1, by push_cast; ring⟩
  have h3 : (ζ ^ (4 * (h : ℤ)) - 1) * (ζ ^ (4 * (h : ℤ)) + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h3 with h2 | h2
  · rw [sub_eq_zero, hζ.zpow_eq_one_iff_dvd] at h2
    have := Int.le_of_dvd (by positivity) h2
    push_cast at this; omega
  · linear_combination h2

def pq {h : ℕ} (hh : 0 < h) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (8 * h)) (X : ℤ) : (ζ ^ (X + h) + ζ ^ (X - h)) * ((ζ ^ (X + h))⁻¹ + (ζ ^ (X - h))⁻¹) = 2 := by
  have hz := zne hh hζ
  have e1 : ζ ^ (X + h) = ζ ^ (X - h) * ζ ^ (2 * (h : ℤ)) := by rw [← zpow_add₀ hz]; congr 1; ring
  have e2 : ζ ^ (2 * (h : ℤ)) * ζ ^ (2 * (h : ℤ)) = -1 := by
    rw [← zpow_add₀ hz, ← om4 hh hζ]; congr 1; ring
  have n1 : ζ ^ (X - h) ≠ 0 := zpow_ne_zero _ hz
  have n2 : ζ ^ (2 * (h : ℤ)) ≠ 0 := zpow_ne_zero _ hz
  rw [e1]
  field_simp
  linear_combination e2

def pq_ne_zero {h : ℕ} (hh : 0 < h) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (8 * h)) (X : ℤ) : ζ ^ (X + h) + ζ ^ (X - h) ≠ 0 := by
  intro h0; have := pq hh hζ X; rw [h0] at this; simp at this

def pq_ne_unit {h : ℕ} (hh : 0 < h) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (8 * h)) (X : ℤ) {A : ℂ} (hA : ‖A‖ = 1) : ζ ^ (X + h) + ζ ^ (X - h) ≠ A := by
  intro h0
  have h1 := pq hh hζ X
  have inv : ∀ e : ℤ, (ζ ^ e)⁻¹ = starRingEnd ℂ (ζ ^ e) := fun e => by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, nrm hh hζ]; simp
  rw [inv, inv, ← map_add, h0, Complex.mul_conj, Complex.normSq_eq_norm_sq, hA] at h1
  norm_num at h1

def IX_zero {h : ℕ} (hh : 0 < h) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (8 * h)) (X Y W : ℤ) (hF : FF ζ X Y W h 1 = 0) (h1 : I ζ Y + I ζ W = 0) : I ζ X = 0 := by
  rw [FF_one] at hF
  have hz := zne hh hζ
  have h2 : I ζ (X + h) + I ζ (X - h) = (ζ ^ ((0:ℤ) + h) + ζ ^ ((0:ℤ) - h)) * I ζ X := by
    simp only [I, zpow_add₀ hz, zpow_sub₀ hz, neg_add, neg_sub, zpow_neg, zpow_zero]
    field_simp; ring
  have h3 : (ζ ^ ((0:ℤ) + h) + ζ ^ ((0:ℤ) - h)) * I ζ X = 0 := by
    rw [← h2]; linear_combination hF + h1
  exact (mul_eq_zero.1 h3).resolve_left (pq_ne_zero hh hζ 0)

def dich {h : ℕ} (hh : 0 < h) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (8 * h)) {q q' : ℕ} (hq' : q' ∣ q) (hqh : q ∣ h) (hq2 : ∀ a : ℤ, (q : ℤ) ∣ 2 * a → (q' : ℤ) ∣ a)
    (X Y W : ℤ) (hF : FF ζ X Y W h 1 = 0) (hG : ∀ r, G q ζ X Y W h r = 0) :
    I ζ Y = I ζ (X + h) ∨ I ζ Y = I ζ (X - h) ∨ I ζ X = 0 ∨
      ((q' : ℤ) ∣ X ∧ (q' : ℤ) ∣ Y ∧ (q' : ℤ) ∣ W) := by
  have hz := zne hh hζ
  have dqh : (q : ℤ) ∣ (h : ℤ) := by exact_mod_cast hqh
  have dq : (q' : ℤ) ∣ (q : ℤ) := by exact_mod_cast hq'
  have Inz : ∀ e : ℤ, ζ ^ e ≠ 0 := fun e => zpow_ne_zero e hz
  have nn : ∀ e : ℤ, ‖-ζ ^ e‖ = 1 := fun e => by rw [norm_neg, nrm hh hζ]
  by_cases hX : (q' : ℤ) ∣ X
  swap
  · have a1 : (q : ℤ) ∣ X + h - X := by simpa using dqh
    have a2 : ¬ (q : ℤ) ∣ -X - h - X := fun hd => hX (hq2 X (by
      have := (dvd_add hd dqh).neg_right; ring_nf at this ⊢; exact this))
    have a3 : (q : ℤ) ∣ X - h - X := by simpa using dqh
    have a4 : ¬ (q : ℤ) ∣ -X + h - X := fun hd => hX (hq2 X (by
      have := (dvd_sub hd dqh).neg_right; ring_nf at this ⊢; exact this))
    have both : ∀ Z : ℤ, (q : ℤ) ∣ Z - X → ¬ (q : ℤ) ∣ -Z - X := fun Z h1 h2 => hX (hq2 X (by
      have := (dvd_add h1 h2).neg_right; ring_nf at this ⊢; exact this))
    have g := hG X
    simp only [G, a1, a2, a3, a4, if_true, if_false] at g
    have fin : ∀ A B : ℂ, ‖A‖ = 1 → ‖B‖ = 1 → ζ ^ (X + h) + ζ ^ (X - h) = A + B →
        A = ζ ^ (X + h) ∨ A = ζ ^ (X - h) := fun A B hA hB e =>
      unit_pair (nrm hh hζ _) (nrm hh hζ _) hA hB e (pq_ne_zero hh hζ X)
    have c1 : ∀ e : ℤ, ζ ^ Y = ζ ^ e → I ζ Y = I ζ e := fun e he => by
      simp only [I, zpow_neg, he]
    have c2 : ∀ e : ℤ, -ζ ^ (-Y) = ζ ^ e → I ζ Y = I ζ e := fun e he => by
      simp only [I, zpow_neg] at he ⊢
      rw [← he, inv_neg, inv_inv]; ring
    by_cases b1 : (q : ℤ) ∣ Y - X
    · have b2 := both Y b1
      by_cases b3 : (q : ℤ) ∣ W - X
      · have b4 := both W b3
        simp only [b1, b2, b3, b4, if_true, if_false] at g
        rcases fin _ _ (nrm hh hζ Y) (nrm hh hζ W) (by linear_combination g) with e | e
        · exact Or.inl (c1 _ e)
        · exact Or.inr (Or.inl (c1 _ e))
      · by_cases b4 : (q : ℤ) ∣ -W - X
        · simp only [b1, b2, b3, b4, if_true, if_false] at g
          rcases fin _ _ (nrm hh hζ Y) (nn (-W)) (by linear_combination g) with e | e
          · exact Or.inl (c1 _ e)
          · exact Or.inr (Or.inl (c1 _ e))
        · simp only [b1, b2, b3, b4, if_true, if_false] at g
          exact absurd (by linear_combination g) (pq_ne_unit hh hζ X (nrm hh hζ Y))
    · by_cases b2 : (q : ℤ) ∣ -Y - X
      · by_cases b3 : (q : ℤ) ∣ W - X
        · have b4 := both W b3
          simp only [b1, b2, b3, b4, if_true, if_false] at g
          rcases fin _ _ (nn (-Y)) (nrm hh hζ W) (by linear_combination g) with e | e
          · exact Or.inl (c2 _ e)
          · exact Or.inr (Or.inl (c2 _ e))
        · by_cases b4 : (q : ℤ) ∣ -W - X
          · simp only [b1, b2, b3, b4, if_true, if_false] at g
            rcases fin _ _ (nn (-Y)) (nn (-W)) (by linear_combination g) with e | e
            · exact Or.inl (c2 _ e)
            · exact Or.inr (Or.inl (c2 _ e))
          · simp only [b1, b2, b3, b4, if_true, if_false] at g
            exact absurd (by linear_combination g) (pq_ne_unit hh hζ X (nn (-Y)))
      · by_cases b3 : (q : ℤ) ∣ W - X
        · have b4 := both W b3
          simp only [b1, b2, b3, b4, if_true, if_false] at g
          exact absurd (by linear_combination g) (pq_ne_unit hh hζ X (nrm hh hζ W))
        · by_cases b4 : (q : ℤ) ∣ -W - X
          · simp only [b1, b2, b3, b4, if_true, if_false] at g
            exact absurd (by linear_combination g) (pq_ne_unit hh hζ X (nn (-W)))
          · simp only [b1, b2, b3, b4, if_true, if_false] at g
            exact absurd (by linear_combination g) (pq_ne_zero hh hζ X)
  · have main : ∀ Y W : ℤ, (∀ r, G q ζ X Y W h r = 0) → ¬ (q' : ℤ) ∣ Y → I ζ Y + I ζ W = 0 := by
      intro Y W hG hY
      have dh : (q' : ℤ) ∣ h := dq.trans dqh
      have a : ∀ e : ℤ, (q' : ℤ) ∣ e → ¬ (q : ℤ) ∣ e - Y := fun e he hd => hY (by
        have := dvd_sub he (dq.trans hd); simpa using this)
      have a1 := a _ (dvd_add hX dh)
      have a2 := a _ (dvd_sub hX.neg_right dh)
      have a3 := a _ (dvd_sub hX dh)
      have a4 := a _ (dvd_add hX.neg_right dh)
      have a5 : ¬ (q : ℤ) ∣ -Y - Y := fun hd => hY (hq2 Y (by
        have := hd.neg_right; ring_nf at this ⊢; exact this))
      have both : (q : ℤ) ∣ W - Y → ¬ (q : ℤ) ∣ -W - Y := fun h1 h2 => hY (hq2 Y (by
        have := (dvd_add h1 h2).neg_right; ring_nf at this ⊢; exact this))
      have g := hG Y
      simp only [G, a1, a2, a3, a4, a5, if_true, if_false, sub_self, dvd_zero] at g
      by_cases b3 : (q : ℤ) ∣ W - Y
      · have b4 := both b3
        simp only [b3, b4, if_true, if_false] at g
        have : ζ ^ W = -ζ ^ Y := by linear_combination -g
        simp only [I, zpow_neg, this, inv_neg]; ring
      · by_cases b4 : (q : ℤ) ∣ -W - Y
        · simp only [b3, b4, if_true, if_false] at g
          have : ζ ^ Y = ζ ^ (-W) := by linear_combination -g
          have h2 : ζ ^ (-Y) = ζ ^ W := by rw [zpow_neg, this, zpow_neg, inv_inv]
          simp only [I, this, h2]; ring
        · simp only [b3, b4, if_false] at g
          exact absurd (by linear_combination -g) (Inz Y)
    by_cases hY : (q' : ℤ) ∣ Y
    · by_cases hW : (q' : ℤ) ∣ W
      · exact Or.inr (Or.inr (Or.inr ⟨hX, hY, hW⟩))
      · refine Or.inr (Or.inr (Or.inl (IX_zero hh hζ X Y W hF ?_)))
        rw [add_comm]
        refine main W Y (fun r => ?_) hW
        rw [← hG r]; simp only [G]; ring
    · exact Or.inr (Or.inr (Or.inl (IX_zero hh hζ X Y W hF (main Y W hG hY))))
end

/-- conclusion of the classification -/
def Concl (ζ : ℂ) (h : ℕ) (X Y W : ℤ) : Prop :=
  I ζ Y = I ζ (X + h) ∨ I ζ Y = I ζ (X - h) ∨ I ζ X = 0 ∨
      (ζ ^ (48 * X) = 1 ∧ ζ ^ (48 * Y) = 1 ∧ ζ ^ (48 * W) = 1)

def I_pow (ζ : ℂ) (p : ℕ) (e : ℤ) : I (ζ ^ p) e = I ζ (p * e) := by
  simp only [I]; rw [← zpow_natCast, ← zpow_mul, ← zpow_mul]; congr 2; ring

def descend {p h : ℕ} {ζ : ℂ} {X Y W : ℤ}
    (hd : (p : ℤ) ∣ X ∧ (p : ℤ) ∣ Y ∧ (p : ℤ) ∣ W) (hF : FF ζ X Y W (p * h : ℕ) 1 = 0)
    (ih : ∀ X Y W : ℤ, FF (ζ ^ p) X Y W h 1 = 0 → Concl (ζ ^ p) h X Y W) :
    Concl ζ (p * h) X Y W := by
  obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩, ⟨W, rfl⟩⟩ := hd
  have e1 : (p : ℤ) * X + (p * h : ℕ) = p * (X + h) := by push_cast; ring
  have e2 : (p : ℤ) * X - (p * h : ℕ) = p * (X - h) := by push_cast; ring
  have := ih X Y W (by rw [FF_one] at hF ⊢; rw [e1, e2] at hF; simp only [I_pow]; exact hF)
  unfold Concl at this ⊢
  rw [e1, e2]
  simp only [I_pow] at this
  have e3 : ∀ E : ℤ, (ζ ^ p) ^ (48 * E) = ζ ^ (48 * (p * E)) := fun E => by
    rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
  rwa [e3, e3, e3] at this

def G_all_zero {q k : ℕ} (hq : 0 < q) (hk : 0 < k) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q * k))
    (X Y W h : ℤ) (hF : ∀ j ∈ Finset.range q, FF ζ X Y W h (1 + j * k) = 0) (r : ℤ) :
    G q ζ X Y W h r = 0 := by
  have := G_id hq hk hζ X Y W h r
  rw [Finset.sum_eq_zero (fun j hj => by rw [hF j hj, mul_zero])] at this
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  exact (mul_eq_zero.1 this.symm).resolve_left hq0

def cop_of {q k : ℕ} (hqk : ∀ r : ℕ, r.Prime → r ∣ q → r ∣ k) (j : ℕ) :
    IsCoprime (1 + (j : ℤ) * k) ((q * k : ℕ) : ℤ) := by
  have : IsCoprime ((1 + j * k : ℕ) : ℤ) ((q * k : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    refine Nat.Coprime.mul_right ?_ ?_ 
    · refine Nat.Coprime.symm (Nat.Coprime.symm (Nat.coprime_of_dvd fun r hr h1 h2 => ?_))
      have h3 := (hqk r hr h2).mul_left j
      have := (Nat.dvd_add_left h3).1 h1
      exact hr.one_lt.ne' (Nat.dvd_one.1 this)
    · simp
  exact_mod_cast this

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
set_option maxRecDepth 100000 in
def zmod5 : ∀ x y w : ZMod 5, (∀ r : ZMod 5, r = x ∨ r = -x ∨ r = y ∨ r = -y ∨ r = w ∨ r = -w) →
    (x = 0 ∧ y ≠ -y ∧ y ≠ 0 ∧ y ≠ w ∧ y ≠ -w) ∨ (y = 0 ∧ x ≠ 0 ∧ w ≠ 0 ∧ x ≠ -x ∧ w ≠ -w ∧ x ≠ w ∧ x ≠ -w) ∨
    (w = 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ≠ -x ∧ y ≠ -y ∧ x ≠ y ∧ x ≠ -y) := by decide

def no_three_half {ζ : ℂ} {m : ℕ} (hm : 0 < m) (hζ : ζ ^ m = 1) (h : 2 * (ζ + ζ⁻¹) = 3) : False := by
  have i1 : IsIntegral ℤ ζ := IsIntegral.of_pow hm (by rw [hζ]; exact isIntegral_one)
  have i2 : IsIntegral ℤ ζ⁻¹ := IsIntegral.of_pow hm (by rw [inv_pow, hζ, inv_one]; exact isIntegral_one)
  have i3 := i1.add i2
  have e : ζ + ζ⁻¹ = algebraMap ℚ ℂ (3 / 2) := by
    simp only [map_div₀, map_ofNat]; linear_combination h / 2
  rw [e] at i3
  have i4 : IsIntegral ℤ (3 / 2 : ℚ) := (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).1 i3
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 i4
  have : (2 * z : ℚ) = 3 := by simp at hz; rw [hz]; norm_num
  have h3 : 2 * z = 3 := by exact_mod_cast this
  omega

def five_case {p h' : ℕ} (hp5' : p = 5) (hh' : 0 < h') {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (8 * (p * h'))) (X Y W : ℤ) (k j0 : ℕ) (K : ℂ)
    (id : ∀ r, (p : ℂ) * G p ζ X Y W (p * h' : ℕ) r = (ζ ^ k) ^ (-(j0 : ℤ) * r) * K)
    (hall : ∀ r : ZMod p, r = X ∨ r = -X ∨ r = Y ∨ r = -Y ∨ r = W ∨ r = -W) : False := by
  subst hp5'
  have hh : 0 < 5 * h' := by positivity
  have hz : ζ ≠ 0 := zne hh hζ
  have hη0 : ζ ^ k ≠ 0 := pow_ne_zero _ hz
  have dv : ∀ a b : ℤ, ((5 : ℕ) : ℤ) ∣ a - b ↔ (a : ZMod 5) = b := by
    intro a b
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  have hzp : (((5 * h' : ℕ) : ℤ) : ZMod 5) = 0 := by push_cast; rw [show (5 : ZMod 5) = 0 by reduce_mod_char]; simp
  have h5 : (5 : ZMod 5) = 0 := by reduce_mod_char
  have hc : ((5 * h' : ℕ) : ℤ) = 5 * (h' : ℤ) := by push_cast; rfl
  simp only [hc] at id
  have g : ∀ r : ℤ, G 5 ζ X Y W (5 * (h' : ℤ)) r =
      (if (X : ZMod 5) = r then ζ ^ (X + 5 * (h' : ℤ)) else 0)
      - (if -(X : ZMod 5) = r then ζ ^ (-X - 5 * (h' : ℤ)) else 0)
      + (if (X : ZMod 5) = r then ζ ^ (X - 5 * (h' : ℤ)) else 0)
      - (if -(X : ZMod 5) = r then ζ ^ (-X + 5 * (h' : ℤ)) else 0)
      - (if (Y : ZMod 5) = r then ζ ^ Y else 0) + (if -(Y : ZMod 5) = r then ζ ^ (-Y) else 0)
      - (if (W : ZMod 5) = r then ζ ^ W else 0) + (if -(W : ZMod 5) = r then ζ ^ (-W) else 0) := by
    intro r
    simp only [G, dv]
    push_cast
    simp only [h5, zero_mul, add_zero, sub_zero]
  have nG : ∀ r, ‖(5:ℂ) * G 5 ζ X Y W (5 * (h' : ℤ)) r‖ = ‖K‖ := by
    intro r
    have := id r
    push_cast at this
    rw [this, norm_mul, ← zpow_natCast, ← zpow_mul, nrm hh hζ, one_mul]
  have nn : ∀ e : ℤ, ‖ζ ^ e‖ = 1 := nrm hh hζ
  have bad : ∀ a b, G 5 ζ X Y W (5 * (h' : ℤ)) a = ζ ^ (X + (5 * (h' : ℤ))) + ζ ^ (X - (5 * (h' : ℤ))) →
      ‖G 5 ζ X Y W (5 * (h' : ℤ)) b‖ = 1 → False := by
    intro a b ha hb
    have h1 := (nG a).trans (nG b).symm
    rw [norm_mul, norm_mul, hb] at h1
    have h2 : ‖G 5 ζ X Y W (5 * (h' : ℤ)) a‖ = 1 := by
      have : ‖(5:ℂ)‖ ≠ 0 := by norm_num
      exact mul_left_cancel₀ this h1
    exact pq_ne_unit hh hζ X h2 (by rw [hc]; exact ha.symm)
  rcases zmod5 X Y W hall with ⟨h1, h2, h3, h4, h5'⟩ | ⟨h1, h2, h3, h4, h5', h6, h7⟩ | ⟨h1, h2, h3, h4, h5', h6, h7⟩
  · have gY := g Y
    have gY' := g (-Y)
    have g0 := g 0
    have e1 : ¬ (0 : ZMod 5) = Y := fun h => h3 h.symm
    have e2 : ¬ (W : ZMod 5) = Y := fun h => h4 h.symm
    have e3 : ¬ -(W : ZMod 5) = Y := fun h => h5' h.symm
    have e4 : ¬ -(Y : ZMod 5) = Y := fun h => h2 h.symm
    have e5 : ¬ (0 : ZMod 5) = -Y := fun h => h3 (neg_eq_zero.1 h.symm)
    have e6 : ¬ (W : ZMod 5) = -Y := fun h => h5' (by rw [h, neg_neg])
    have e7 : ¬ -(W : ZMod 5) = -Y := fun h => h4 (neg_injective h).symm
    have e8 : ¬ (Y : ZMod 5) = 0 := h3
    have e9 : ¬ -(Y : ZMod 5) = 0 := fun h => h3 (neg_eq_zero.1 h)
    have hW0 : ¬ (W : ZMod 5) = 0 := by
      intro hw
      have := hall
      rw [h1, hw] at this
      revert this
      generalize (Y : ZMod 5) = y
      revert y; decide
    have e10 : ¬ -(W : ZMod 5) = 0 := fun h => hW0 (neg_eq_zero.1 h)
    push_cast at gY gY' g0
    simp only [h1, e1, e2, e3, e4, e5, e6, e7, h2, neg_zero, if_true, if_false, e8, e9, hW0, e10] at gY gY' g0
    have i1 := id Y
    have i2 := id (-Y)
    have i3 := id 0
    push_cast at gY gY' g0 i1 i2 i3
    rw [gY] at i1; rw [gY'] at i2; rw [g0] at i3
    simp only [mul_zero, zpow_zero, one_mul] at i3
    have hpr : (ζ ^ k) ^ (-(j0 : ℤ) * Y) * (ζ ^ k) ^ (-(j0 : ℤ) * -Y) = 1 := by
      rw [← zpow_add₀ hη0]; ring_nf; simp
    have hpr2 : ζ ^ Y * ζ ^ (-Y) = 1 := by rw [← zpow_add₀ hz]; simp
    have hsq : (ζ ^ (X + 5 * (h' : ℤ)) - ζ ^ (-X - 5 * (h' : ℤ)) + ζ ^ (X - 5 * (h' : ℤ)) - ζ ^ (-X + 5 * (h' : ℤ))) ^ 2 = -1 := by
      have h25 : (5:ℂ)^2 * (ζ ^ (X + 5 * (h' : ℤ)) - ζ ^ (-X - 5 * (h' : ℤ)) + ζ ^ (X - 5 * (h' : ℤ)) - ζ ^ (-X + 5 * (h' : ℤ))) ^ 2 = 5 ^ 2 * (-1) := by
        have l1 : (5:ℂ)^2 * (ζ ^ (X + 5 * (h' : ℤ)) - ζ ^ (-X - 5 * (h' : ℤ)) + ζ ^ (X - 5 * (h' : ℤ)) - ζ ^ (-X + 5 * (h' : ℤ))) ^ 2 = K * K := by
          rw [← i3]; ring
        have l2 : K * K = ((ζ ^ k) ^ (-(j0 : ℤ) * Y) * K) * ((ζ ^ k) ^ (-(j0 : ℤ) * -Y) * K) := by
          linear_combination (-K * K) * hpr
        rw [l1, l2, ← i1, ← i2]
        linear_combination (-25 : ℂ) * hpr2
      exact mul_left_cancel₀ (by norm_num) h25
    refine no_three_half (ζ := ζ ^ (2 * X)) (m := 8 * (5 * h')) (by positivity) ?_ ?_
    · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    · have om := om4 hh hζ
      push_cast at om
      have n1 : ζ ^ X ≠ 0 := zpow_ne_zero _ hz
      have n2 : ζ ^ (5 * (h' : ℤ)) ≠ 0 := zpow_ne_zero _ hz
      have om' : (ζ ^ (5 * (h' : ℤ))) ^ 4 = -1 := by
        rw [← om, ← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
      have hX2 : ζ ^ (2 * X) = (ζ ^ X) ^ 2 := by rw [mul_comm, zpow_mul]; norm_cast
      rw [hX2]
      simp only [zpow_add₀ hz, zpow_sub₀ hz, zpow_neg] at hsq
      generalize ζ ^ X = x at *
      generalize ζ ^ (5 * (h' : ℤ)) = o at *
      have hsq' : (x * x - 1) ^ 2 * (o ^ 2 + 1) ^ 2 = - (x * o) ^ 2 := by
        field_simp at hsq
        linear_combination hsq
      have h3 : o ^ 2 * (2 * (x * x - 1) ^ 2 + x ^ 2) = 0 := by
        linear_combination hsq' - (x * x - 1) ^ 2 * om'
      have h4 := (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ n2)
      field_simp
      linear_combination h4
  · refine bad X W ?_ ?_
    · have gX := g X
      have e1 : ¬ -(X : ZMod 5) = X := fun h => h4 h.symm
      have e2 : ¬ (0 : ZMod 5) = X := fun h => h2 h.symm
      have e3 : ¬ (W : ZMod 5) = X := fun h => h6 h.symm
      have e4 : ¬ -(W : ZMod 5) = X := fun h => h7 h.symm
      push_cast at gX ⊢
      simp only [h1, e1, e2, e3, e4, neg_zero, if_true, if_false] at gX
      rw [gX]; ring
    · have gW := g W
      have e1 : ¬ (X : ZMod 5) = W := h6
      have e2 : ¬ -(X : ZMod 5) = W := fun h => h7 (by rw [← h, neg_neg])
      have e3 : ¬ (0 : ZMod 5) = W := fun h => h3 h.symm
      have e4 : ¬ -(W : ZMod 5) = W := fun h => h5' h.symm
      push_cast at gW ⊢
      simp only [h1, e1, e2, e3, e4, neg_zero, if_true, if_false] at gW
      rw [gW]
      have := nn W
      simpa using this
  · refine bad X Y ?_ ?_
    · have gX := g X
      have e1 : ¬ -(X : ZMod 5) = X := fun h => h4 h.symm
      have e2 : ¬ (0 : ZMod 5) = X := fun h => h2 h.symm
      have e3 : ¬ (Y : ZMod 5) = X := fun h => h6 h.symm
      have e4 : ¬ -(Y : ZMod 5) = X := fun h => h7 h.symm
      push_cast at gX ⊢
      simp only [h1, e1, e2, e3, e4, neg_zero, if_true, if_false] at gX
      rw [gX]; ring
    · have gW := g Y
      have e1 : ¬ (X : ZMod 5) = Y := h6
      have e2 : ¬ -(X : ZMod 5) = Y := fun h => h7 (by rw [← h, neg_neg])
      have e3 : ¬ (0 : ZMod 5) = Y := fun h => h3 h.symm
      have e4 : ¬ -(Y : ZMod 5) = Y := fun h => h5' h.symm
      push_cast at gW ⊢
      simp only [h1, e1, e2, e3, e4, neg_zero, if_true, if_false] at gW
      rw [gW]
      have := nn Y
      simpa using this

def prime_case {p h' : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hh' : 0 < h') (hnd : ¬ p ∣ h') {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (8 * (p * h'))) (X Y W : ℤ) (hF : FF ζ X Y W (p * h' : ℕ) 1 = 0) (r : ℤ) :
    G p ζ X Y W (p * h' : ℕ) r = 0 := by
  have hh : 0 < p * h' := by positivity
  set k := 8 * h' with hk
  have hkp : 0 < k := by positivity
  have hζ' : IsPrimitiveRoot ζ (p * k) := by rw [show p * k = 8 * (p * h') by rw [hk]; ring]; exact hζ
  have hpk : Nat.Coprime k p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, hk]
    intro hd
    rcases hp.dvd_mul.1 hd with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h1))
      omega
    · exact hnd h1
  -- the bad j
  have : Fact p.Prime := ⟨hp⟩
  have hk0 : (k : ZMod p) ≠ 0 := by
    intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.Coprime.eq_one_of_dvd hpk.symm h0; omega
  set j0 := (-(k : ZMod p)⁻¹).val with hj0
  have hj0p : j0 < p := ZMod.val_lt _
  have good : ∀ j < p, j ≠ j0 → FF ζ X Y W (p * h' : ℕ) (1 + (j : ℤ) * k) = 0 := by
    intro j hj hne
    refine FF_zero (by positivity) hζ' X Y W _ hF _ ?_
    have : IsCoprime ((1 + j * k : ℕ) : ℤ) ((p * k : ℕ) : ℤ) := by
      rw [Nat.isCoprime_iff_coprime]
      refine Nat.Coprime.mul_right ?_ (by simp)
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff]
      intro h0
      push_cast at h0
      have h1 : (j : ZMod p) = -(k : ZMod p)⁻¹ := by
        have h2 : (j : ZMod p) * k = -1 := by linear_combination h0
        rw [← mul_one (j : ZMod p), ← mul_inv_cancel₀ hk0, ← mul_assoc, h2]; ring
      apply hne
      rw [hj0, ← h1, ZMod.val_natCast, Nat.mod_eq_of_lt hj]
    exact_mod_cast this
  set K := FF ζ X Y W (p * h' : ℕ) (1 + (j0 : ℤ) * k) with hK
  have hz : ζ ≠ 0 := zne hh hζ
  have hη0 : ζ ^ k ≠ 0 := pow_ne_zero _ hz
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have id : ∀ r, (p : ℂ) * G p ζ X Y W (p * h' : ℕ) r = (ζ ^ k) ^ (-(j0 : ℤ) * r) * K := by
    intro r
    rw [← G_id hp.pos hkp hζ' X Y W _ r]
    rw [Finset.sum_eq_single j0]
    · intro j hj hne
      rw [good j (Finset.mem_range.1 hj) hne, mul_zero]
    · intro hn; exact absurd (Finset.mem_range.2 hj0p) hn
  suffices hK0 : K = 0 by
    have := id r; rw [hK0, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hp0
  -- divisibility translation
  have dv : ∀ a b : ℤ, (p : ℤ) ∣ a - b ↔ (a : ZMod p) = b := by
    intro a b
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  have hh0 : ((p * h' : ℕ) : ℤ) = (p : ℤ) * h' := by push_cast; rfl
  have hzp : (((p * h' : ℕ) : ℤ) : ZMod p) = 0 := by rw [hh0]; push_cast; simp
  by_cases hall : ∀ r : ZMod p, r = X ∨ r = -X ∨ r = Y ∨ r = -Y ∨ r = W ∨ r = -W
  · exfalso
    have hcard : p ≤ 6 := by
      have : (Finset.univ : Finset (ZMod p)) ⊆ ({(X : ZMod p), -(X : ZMod p), (Y : ZMod p), -(Y : ZMod p), (W : ZMod p), -(W : ZMod p)} : Finset (ZMod p)) := by
        intro r _; simpa using hall r
      have h2 := Finset.card_le_card this
      rw [Finset.card_univ, ZMod.card] at h2
      exact h2.trans Finset.card_le_six
    have hp5' : p = 5 := by
      have : p ≠ 6 := fun h6 => absurd (h6 ▸ hp) (by norm_num)
      omega
    exact five_case hp5' hh' hζ X Y W k j0 K id hall
  · push Not at hall
    obtain ⟨r0, a1, a2, a3, a4, a5, a6⟩ := hall
    have hr : ((r0.val : ℤ) : ZMod p) = r0 := by simp
    have h0 : G p ζ X Y W (p * h' : ℕ) (r0.val : ℤ) = 0 := by
      simp only [G, dv, hr]
      push_cast [hzp]
      simp only [CharP.cast_eq_zero, zero_mul, add_zero, sub_zero, a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, a6.symm, if_false]
    have := id (r0.val : ℤ)
    rw [h0, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (zpow_ne_zero _ hη0)

def classify (h : ℕ) : 0 < h → ∀ (ζ : ℂ), IsPrimitiveRoot ζ (8 * h) → ∀ (X Y W : ℤ),
    FF ζ X Y W h 1 = 0 → Concl ζ h X Y W := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
  intro hh ζ hζ X Y W hF
  have step : ∀ (q q' h' : ℕ), h = q' * h' → 1 < q' → q' ∣ q → q ∣ h →
      (∀ a : ℤ, (q : ℤ) ∣ 2 * a → (q' : ℤ) ∣ a) → (∀ r, G q ζ X Y W h r = 0) → Concl ζ h X Y W := by
    intro q q' h' e hq1 hq' hqh hq2 hG
    rcases dich hh hζ hq' hqh hq2 X Y W hF hG with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · subst e
      have hh' : 0 < h' := Nat.pos_of_mul_pos_left hh
      refine descend h1 hF fun X Y W hF' => ih h' (by nlinarith) hh' _ ?_ X Y W hF'
      exact hζ.pow (by positivity) (by ring)
  have stepq : ∀ (q q' h' : ℕ), h = q' * h' → 1 < q' → q' ∣ q → q ∣ h →
      (∀ a : ℤ, (q : ℤ) ∣ 2 * a → (q' : ℤ) ∣ a) → (∀ k, 8 * h = q * k → ∀ r : ℕ, r.Prime → r ∣ q → r ∣ k) →
      Concl ζ h X Y W := by
    intro q q' h' e hq1 hq' hqh hq2 hk
    refine step q q' h' e hq1 hq' hqh hq2 fun r => ?_
    obtain ⟨k, hk1⟩ : q ∣ 8 * h := hqh.mul_left 8
    have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hqh hh
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; omega
      · exact h0
    have hζ' : IsPrimitiveRoot ζ (q * k) := hk1 ▸ hζ
    refine G_all_zero hq0 hk0 hζ' X Y W h (fun j _ => ?_) r
    exact FF_zero (by positivity) hζ' X Y W h hF _ (cop_of (hk k hk1) j)
  by_cases h5 : ∃ p, p.Prime ∧ 5 ≤ p ∧ p ∣ h
  · obtain ⟨p, hp, hp5, h', rfl⟩ := h5
    have hodd : ∀ a : ℤ, (p : ℤ) ∣ 2 * a → (p : ℤ) ∣ a := fun a ha => by
      rcases (Nat.prime_iff_prime_int.1 hp).dvd_mul.1 ha with h1 | h1
      · have := Int.le_of_dvd (by norm_num) h1; omega
      · exact h1
    by_cases hd : p ∣ h'
    · refine stepq p p h' rfl hp.one_lt dvd_rfl ⟨h', rfl⟩ hodd ?_
      intro k hk r hr hrp
      rw [(Nat.prime_dvd_prime_iff_eq hr hp).1 hrp]
      have : k = 8 * h' := by
        have : p * k = p * (8 * h') := by rw [← hk]; ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos this
      rw [this]; exact hd.mul_left 8
    · exact step p p h' rfl hp.one_lt dvd_rfl ⟨h', rfl⟩ hodd
        (prime_case hp hp5 (Nat.pos_of_mul_pos_left hh) hd hζ X Y W hF)
  by_cases h4 : 4 ∣ h
  · obtain ⟨c, rfl⟩ := h4
    refine stepq 4 2 (2 * c) (by ring) (by norm_num) (by norm_num) ⟨c, rfl⟩ (fun a ha => by
      push_cast at ha ⊢; omega) ?_
    intro k hk r hr hr4
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 from hr4))
    subst this; omega
  by_cases h9 : 9 ∣ h
  · obtain ⟨c, rfl⟩ := h9
    refine stepq 3 3 (3 * c) (by ring) (by norm_num) (by norm_num) ⟨3 * c, by ring⟩ (fun a ha => by
      push_cast at ha ⊢; omega) ?_
    intro k hk r hr hr4
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 hr4
    subst this; omega
  have h6 : h ∣ 6 := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hk
    rcases k with _ | _ | k
    · simp
    · simp at hk ⊢
      have : p < 5 := by by_contra hc; exact h5 ⟨p, hp, by omega, hk⟩
      interval_cases p
      · exact absurd hp (by norm_num)
      · exact absurd hp (by norm_num)
      · norm_num
      · norm_num
      · exact absurd hp (by norm_num)
    · have hk2 : p ^ 2 ∣ h := (pow_dvd_pow p (by omega)).trans hk
      have hp1 : p ∣ h := (dvd_pow_self p (by norm_num)).trans hk2
      have : p < 5 := by by_contra hc; exact h5 ⟨p, hp, by omega, hp1⟩
      interval_cases p
      · exact absurd hp (by norm_num)
      · exact absurd hp (by norm_num)
      · exact absurd hk2 h4
      · exact absurd hk2 h9
      · exact absurd hp (by norm_num)
  refine Or.inr (Or.inr (Or.inr ?_))
  have : ∀ E : ℤ, ζ ^ (48 * E) = 1 := fun E => by
    rw [hζ.zpow_eq_one_iff_dvd]
    obtain ⟨c, hc⟩ := h6
    exact ⟨c * E, by push_cast; rw [show (48:ℤ) = 8 * 6 by norm_num, show (6:ℤ) = h * c by exact_mod_cast hc]; ring⟩
  exact ⟨this X, this Y, this W⟩
end OMA.Aux338423
namespace OMA.Aux338423

def Sp (n a b c : ℕ) : Prop := ∃ t ∈ SL, 96 * a = t.1 * n ∧ 96 * b = t.2.1 * n ∧ 96 * c = t.2.2 * n

noncomputable def om : ℂ := Complex.exp (2 * Real.pi * Complex.I / 48)

def om_prim : IsPrimitiveRoot om 48 := by
  have := Complex.isPrimitiveRoot_exp 48 (by norm_num); simpa [om] using this

def om_nat (j : ℤ) : om ^ j = om ^ (j % 48).toNat ∧ om ^ (-j) = om ^ (48 - (j % 48).toNat) := by
  have h48 : om ^ (48 : ℤ) = 1 := by
    rw [show (48 : ℤ) = ((48 : ℕ) : ℤ) from rfl, zpow_natCast]; exact om_prim.pow_eq_one
  have e1 : j = (j % 48).toNat + 48 * (j / 48) := by have := Int.emod_add_mul_ediv j 48; lia
  have e2 : -j = ((48 - (j % 48).toNat : ℕ) : ℤ) + 48 * (-(j / 48) - 1) := by
    have := Int.emod_add_mul_ediv j 48; have := Int.emod_nonneg j (by norm_num : (48 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos j (by norm_num : (0 : ℤ) < 48); push_cast; lia
  have hz : om ≠ 0 := om_prim.ne_zero (by norm_num)
  constructor
  · conv_lhs => rw [e1]
    rw [zpow_add₀ hz, zpow_mul, h48, one_zpow, mul_one, zpow_natCast]
  · rw [e2, zpow_add₀ hz, zpow_mul, h48, one_zpow, mul_one, zpow_natCast]

def toNat_lt (j : ℤ) : (j % 48).toNat < 48 := by
  have := Int.emod_lt_of_pos j (by norm_num : (0 : ℤ) < 48); have := Int.emod_nonneg j (by norm_num : (48 : ℤ) ≠ 0); lia

section

def sn_eq_iff {n : ℕ} (hn : 0 < n) (x y : ℤ) : sn n x = sn n y ↔ ∃ t : ℤ, x - y = 8 * n * t ∨ x + y - 4 * n = 8 * n * t := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hpi := Real.pi_ne_zero
  rw [sn, sn, Real.sin_eq_sin_iff]
  constructor
  · rintro ⟨t, h | h⟩
    · refine ⟨-t, Or.inl ?_⟩
      field_simp at h
      have : ((x - y : ℤ) : ℝ) = ((8 * n * (-t) : ℤ) : ℝ) := by push_cast; nlinarith [h]
      exact_mod_cast this
    · refine ⟨t, Or.inr ?_⟩
      field_simp at h
      have : ((x + y - 4 * n : ℤ) : ℝ) = ((8 * n * t : ℤ) : ℝ) := by push_cast; nlinarith [h]
      exact_mod_cast this
  · rintro ⟨t, h | h⟩
    · refine ⟨-t, Or.inl ?_⟩
      have : (x : ℝ) = y + 8 * n * t := by
        have := congrArg (fun z : ℤ => (z : ℝ)) h; push_cast at this; grind
      rw [this]; push_cast; field_simp; grind
    · refine ⟨t, Or.inr ?_⟩
      have : (x : ℝ) = 8 * n * t + 4 * n - y := by
        have := congrArg (fun z : ℤ => (z : ℝ)) h; push_cast at this; grind
      rw [this]; field_simp; grind

def dv8 {n : ℕ} (hn : 0 < n) (z : ℤ) (h1 : -24 * (n : ℤ) < z) (h2 : z < 24 * n) :
    (∃ t : ℤ, z = 8 * n * t) ↔ z = -16 * n ∨ z = -8 * n ∨ z = 0 ∨ z = 8 * n ∨ z = 16 * n := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  constructor
  · rintro ⟨t, rfl⟩
    have a : t < 3 := by by_contra hc; nlinarith
    have b : -3 < t := by by_contra hc; nlinarith
    interval_cases t <;> lia
  · rintro (h | h | h | h | h)
    exacts [⟨-2, by rw [h]; grind⟩, ⟨-1, by rw [h]; grind⟩, ⟨0, by rw [h]; grind⟩, ⟨1, by rw [h]; grind⟩, ⟨2, by rw [h]; grind⟩]

def sn_eq_iff' {n : ℕ} (hn : 0 < n) (x y : ℤ) (h1 : -24 * (n : ℤ) < x - y) (h2 : x - y < 24 * n) (h3 : -24 * (n : ℤ) < x + y - 4 * n)
    (h4 : x + y - 4 * n < 24 * n) : sn n x = sn n y ↔
    ((x - y = -16 * n ∨ x - y = -8 * n ∨ x - y = 0 ∨ x - y = 8 * n ∨ x - y = 16 * n) ∨
     (x + y - 4 * n = -16 * n ∨ x + y - 4 * n = -8 * n ∨ x + y - 4 * n = 0 ∨ x + y - 4 * n = 8 * n ∨ x + y - 4 * n = 16 * n)) := by
  rw [sn_eq_iff hn, exists_or, dv8 hn _ h1 h2, dv8 hn _ h3 h4]

def snpm {n : ℕ} (hn : 0 < n) (X : ℤ) : sn n (X + n) + sn n (X - n) = √2 * sn n X := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e1 : sn n (X + n) = Real.sin (Real.pi * X / (4 * n) + Real.pi / 4) := by
    rw [sn]; congr 1; push_cast; field_simp
  have e2 : sn n (X - n) = Real.sin (Real.pi * X / (4 * n) - Real.pi / 4) := by
    rw [sn]; congr 1; push_cast; field_simp
  rw [e1, e2, sn, Real.sin_add, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; grind

section atoms
def at1 {n : ℕ} (hn : 0 < n) (a : ℕ) (b : ℕ) (c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) : sn n (8 * ((a : ℤ) - b - c) + n) = sn n (8 * ((a : ℤ) + c - b) + n) ↔
    ((c = 0 ∨ 2 * c = n) ∨ (8 * a + 7 * n = 8 * b ∨ 8 * a + 3 * n = 8 * b ∨ 8 * a = 8 * b + n ∨ 8 * a = 8 * b + 5 * n)) := by
  rw [sn_eq_iff' hn _ _ (by lia) (by lia) (by lia) (by lia)]; lia
def at2 {n : ℕ} (hn : 0 < n) (a : ℕ) (b : ℕ) (c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) : sn n (8 * ((c : ℤ) - b - a) - n) = sn n (8 * ((a : ℤ) + c - b) - n) ↔
    ((a = 0 ∨ 2 * a = n) ∨ (8 * c + 5 * n = 8 * b ∨ 8 * c + n = 8 * b ∨ 8 * c = 8 * b + 3 * n ∨ 8 * c = 8 * b + 7 * n)) := by
  rw [sn_eq_iff' hn _ _ (by lia) (by lia) (by lia) (by lia)]; lia
def at3 {n : ℕ} (hn : 0 < n) (a : ℕ) (b : ℕ) (c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) : sn n (8 * ((a : ℤ) - b - c) + n) = sn n (8 * ((a : ℤ) + c - b) - n) ↔
    ((8 * c = n ∨ 8 * c = 5 * n) ∨ (8 * a + 6 * n = 8 * b ∨ 8 * a + 2 * n = 8 * b ∨ 8 * a = 8 * b + 2 * n ∨ 8 * a = 8 * b + 6 * n)) := by
  rw [sn_eq_iff' hn _ _ (by lia) (by lia) (by lia) (by lia)]; lia
def at4 {n : ℕ} (hn : 0 < n) (a : ℕ) (b : ℕ) (c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) : sn n (8 * ((c : ℤ) - b - a) - n) = sn n (8 * ((a : ℤ) + c - b) + n) ↔
    ((8 * a = 3 * n ∨ 8 * a = 7 * n) ∨ (8 * c + 6 * n = 8 * b ∨ 8 * c + 2 * n = 8 * b ∨ 8 * c = 8 * b + 2 * n ∨ 8 * c = 8 * b + 6 * n)) := by
  rw [sn_eq_iff' hn _ _ (by lia) (by lia) (by lia) (by lia)]; lia
def at5 {n : ℕ} (hn : 0 < n) (a : ℕ) (b : ℕ) (c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) : sn n (8 * ((a : ℤ) + c - b)) = 0 ↔
    (8 * a + 8 * c + 4 * n = 8 * b ∨ 8 * a + 8 * c = 8 * b ∨ 8 * a + 8 * c = 8 * b + 4 * n ∨ 8 * a + 8 * c = 8 * b + 8 * n ∨ 8 * a + 8 * c = 8 * b + 12 * n) := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have ha' : (a : ℤ) < n := by exact_mod_cast ha
  have hb' : (b : ℤ) < n := by exact_mod_cast hb
  have hc' : (c : ℤ) < n := by exact_mod_cast hc
  rw [sn_zero_iff hn]
  constructor
  · rintro ⟨t, ht⟩
    have u : t < 4 := by by_contra hcc; nlinarith
    have v : -2 < t := by by_contra hcc; nlinarith
    interval_cases t <;> lia
  · intro h
    rcases h with h | h | h | h | h
    exacts [⟨-1, by lia⟩, ⟨0, by lia⟩, ⟨1, by lia⟩, ⟨2, by lia⟩, ⟨3, by lia⟩]
def at6 {n : ℕ} (hn : 0 < n) (a : ℕ) (b : ℕ) (c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) : sn n (8 * ((a : ℤ) - b - c) + n) = sn n (8 * ((c : ℤ) - b - a) - n + 4 * n) ↔
    ((b = 0 ∨ 2 * b = n) ∨ (8 * a + 7 * n = 8 * c ∨ 8 * a + 3 * n = 8 * c ∨ 8 * a = 8 * c + n ∨ 8 * a = 8 * c + 5 * n)) := by
  rw [sn_eq_iff' hn _ _ (by lia) (by lia) (by lia) (by lia)]; lia
end atoms

/-- the three families, real form -/
def Fm_iff {n : ℕ} (hn : 0 < n) (a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) :
    Fm n a b c ↔
    (sn n (8 * ((a : ℤ) - b - c) + n) = sn n (8 * ((a : ℤ) + c - b) + n) ∧ sn n (8 * ((c : ℤ) - b - a) - n) = sn n (8 * ((a : ℤ) + c - b) - n)) ∨
    (sn n (8 * ((a : ℤ) - b - c) + n) = sn n (8 * ((a : ℤ) + c - b) - n) ∧ sn n (8 * ((c : ℤ) - b - a) - n) = sn n (8 * ((a : ℤ) + c - b) + n)) ∨
    (sn n (8 * ((a : ℤ) + c - b)) = 0 ∧ sn n (8 * ((a : ℤ) - b - c) + n) = sn n (8 * ((c : ℤ) - b - a) - n + 4 * n)) := by
  rw [at1 hn a b c ha hb hc, at2 hn a b c ha hb hc, at3 hn a b c ha hb hc, at4 hn a b c ha hb hc, at5 hn a b c ha hb hc,
    at6 hn a b c ha hb hc]
  rfl

def E_zpow {n : ℕ} (hn : 0 < n) (e : ℤ) : (E n 1) ^ e = E n e := by
  rw [E, E, ← Complex.exp_int_mul]; congr 1; push_cast; grind

def E1_prim {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (E n 1) (8 * n) := by
  have : E n 1 = Complex.exp (2 * Real.pi * Complex.I / ((8 * n : ℕ) : ℂ)) := by
    rw [E]; congr 1; have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast; field_simp; grind
  rw [this]; exact Complex.isPrimitiveRoot_exp _ (by positivity)

def I_E {n : ℕ} (hn : 0 < n) (e : ℤ) : I (E n 1) e = 2 * Complex.I * (sn n e : ℂ) := by
  rw [I, E_zpow hn, E_zpow hn]
  apply Complex.ext
  · simp only [Complex.sub_re, E_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    push_cast
    rw [show Real.pi * -(e : ℝ) / (4 * n) = -(Real.pi * e / (4 * n)) by grind, Real.cos_neg]; grind
  · simp only [Complex.sub_im, E_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, sn]
    push_cast
    rw [show Real.pi * -(e : ℝ) / (4 * n) = -(Real.pi * e / (4 * n)) by grind, Real.sin_neg]; grind

def I_inj {n : ℕ} (hn : 0 < n) {x y : ℤ} (h : I (E n 1) x = I (E n 1) y) : sn n x = sn n y := by
  rw [I_E hn, I_E hn] at h
  have : (sn n x : ℂ) = sn n y := mul_left_cancel₀ (by simp) h
  exact_mod_cast this

def E_om {n : ℕ} (hn : 0 < n) (e j : ℤ) (h : 6 * e = n * j) : E n e = om ^ j := by
  rw [om, ← Complex.exp_int_mul, E]
  congr 1
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h' : (6 : ℂ) * e = n * j := by exact_mod_cast h
  have : (e : ℂ) = n * j / 6 := by rw [← h']; grind
  push_cast; rw [this]; field_simp; grind

def h1_scale {n : ℕ} (hn : 0 < n) (m k l : ℕ) (hm : 0 < m) : h1 (m * n) (m * k) (m * l) ↔ h1 n k l := by
  simp only [h1, Nat.mul_left_comm _ m, ← Nat.mul_add, Nat.mul_lt_mul_left hm, Nat.mul_right_inj hm.ne', Nat.mul_le_mul_left_iff hm]
def h2_scale {n : ℕ} (hn : 0 < n) (m k l : ℕ) (hm : 0 < m) : h2 (m * n) (m * k) (m * l) ↔ h2 n k l := by
  simp only [h2, Nat.mul_left_comm _ m, ← Nat.mul_add, Nat.mul_lt_mul_left hm, Nat.mul_right_inj hm.ne', Nat.mul_le_mul_left_iff hm,
    Nat.mul_pos_iff_of_pos_left hm]
def ng_scale {n : ℕ} (hn : 0 < n) (m k : ℕ) (hm : 0 < m) : ng (m * n) (m * k) = m * ng n k := by
  unfold ng
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk, if_neg (by positivity), Nat.mul_sub]
def h3_scale {n : ℕ} (hn : 0 < n) (m k l : ℕ) (hm : 0 < m) : h3 (m * n) (m * k) (m * l) ↔ h3 n k l := by
  unfold h3; rw [ng_scale hn m k hm, ng_scale hn m l hm, h1_scale hn m _ _ hm]
def Fm_scale {n : ℕ} (hn : 0 < n) (m a b c : ℕ) (hm : 0 < m) : Fm (m * n) (m * a) (m * b) (m * c) ↔ Fm n a b c := by
  simp only [Fm, Nat.mul_left_comm _ m, ← Nat.mul_add, Nat.mul_right_inj hm.ne', mul_eq_zero, hm.ne', false_or]
end

end OMA.Aux338423
namespace OMA.Aux338423
open OMA.S_oeis_a338423

section

def DD_pm {n : ℕ} (hn : 0 < n) (a b c : ℕ) : DD n a b c ↔ √2 * sn n (8 * ((a : ℤ) + c - b)) = sn n (8 * ((a : ℤ) - b - c) + n) + sn n (8 * ((c : ℤ) - b - a) - n) := by
  rw [DD, snpm hn]

def snv {n : ℕ} (hn : 0 < n) (e j r : ℤ) (h : 6 * e = n * j) (hr : j % 48 = r) : sn n e = Real.sin (Real.pi * r / 24) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e1 : (e : ℝ) = n * j / 6 := by
    have : ((6 * e : ℤ) : ℝ) = ((n * j : ℤ) : ℝ) := by rw [h]
    push_cast at this; linarith
  have e2 : j = r + 48 * (j / 48) := by have := Int.emod_add_mul_ediv j 48; lia
  rw [sn, e1, e2]
  rw [show Real.pi * ((n : ℝ) * ((r + 48 * (j / 48) : ℤ) : ℝ) / 6) / (4 * n) = Real.pi * r / 24 + ((j / 48 : ℤ) : ℝ) * (2 * Real.pi) by
    push_cast; field_simp; ring]
  exact Real.sin_add_int_mul_two_pi _ _
end

def sv24 : Real.sin (Real.pi * (24 : ℤ) / 24) = 0 := by
  rw [show Real.pi * ((24 : ℤ) : ℝ) / 24 = Real.pi by push_cast; ring, Real.sin_pi]
def sv0 : Real.sin (Real.pi * (0 : ℤ) / 24) = 0 := by simp
def sv4 : Real.sin (Real.pi * (4 : ℤ) / 24) = 1 / 2 := by
  rw [show Real.pi * ((4 : ℤ) : ℝ) / 24 = Real.pi / 6 by push_cast; ring, Real.sin_pi_div_six]
def sv20 : Real.sin (Real.pi * (20 : ℤ) / 24) = 1 / 2 := by
  rw [show Real.pi * ((20 : ℤ) : ℝ) / 24 = Real.pi - Real.pi / 6 by push_cast; ring, Real.sin_pi_sub, Real.sin_pi_div_six]
def sv28 : Real.sin (Real.pi * (28 : ℤ) / 24) = -1 / 2 := by
  rw [show Real.pi * ((28 : ℤ) : ℝ) / 24 = Real.pi / 6 + Real.pi by push_cast; ring, Real.sin_add_pi, Real.sin_pi_div_six]; ring
def sv44 : Real.sin (Real.pi * (44 : ℤ) / 24) = -1 / 2 := by
  rw [show Real.pi * ((44 : ℤ) : ℝ) / 24 = (Real.pi - Real.pi / 6) + Real.pi by push_cast; ring, Real.sin_add_pi,
    Real.sin_pi_sub, Real.sin_pi_div_six]; ring
def sv6 : Real.sin (Real.pi * (6 : ℤ) / 24) = √2 / 2 := by
  rw [show Real.pi * ((6 : ℤ) : ℝ) / 24 = Real.pi / 4 by push_cast; ring, Real.sin_pi_div_four]
def sv18 : Real.sin (Real.pi * (18 : ℤ) / 24) = √2 / 2 := by
  rw [show Real.pi * ((18 : ℤ) : ℝ) / 24 = Real.pi - Real.pi / 4 by push_cast; ring, Real.sin_pi_sub, Real.sin_pi_div_four]
def sv30 : Real.sin (Real.pi * (30 : ℤ) / 24) = -(√2 / 2) := by
  rw [show Real.pi * ((30 : ℤ) : ℝ) / 24 = Real.pi / 4 + Real.pi by push_cast; ring, Real.sin_add_pi, Real.sin_pi_div_four]
def sv42 : Real.sin (Real.pi * (42 : ℤ) / 24) = -(√2 / 2) := by
  rw [show Real.pi * ((42 : ℤ) : ℝ) / 24 = (Real.pi - Real.pi / 4) + Real.pi by push_cast; ring, Real.sin_add_pi,
    Real.sin_pi_sub, Real.sin_pi_div_four]

def DD_sp {n : ℕ} (hn : 0 < n) (a b c : ℕ) (h : Sp n a b c) : DD n a b c := by
  rw [DD_pm hn]
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨t, ht, h1, h2, h3⟩ := h
  simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at h1 h2 h3
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (-4) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-48) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-18) := by lia
    rw [snv hn _ _ 44 hX (by norm_num), snv hn _ _ 0 hY (by norm_num), snv hn _ _ 30 hW (by norm_num)]; simp only [sv44, sv0, sv30]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (-6) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-52) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-20) := by lia
    rw [snv hn _ _ 42 hX (by norm_num), snv hn _ _ 44 hY (by norm_num), snv hn _ _ 28 hW (by norm_num)]; simp only [sv42, sv44, sv28]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (-4) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-54) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-24) := by lia
    rw [snv hn _ _ 44 hX (by norm_num), snv hn _ _ 42 hY (by norm_num), snv hn _ _ 24 hW (by norm_num)]; simp only [sv44, sv42, sv24]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (4) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-42) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-24) := by lia
    rw [snv hn _ _ 4 hX (by norm_num), snv hn _ _ 6 hY (by norm_num), snv hn _ _ 24 hW (by norm_num)]; simp only [sv4, sv6, sv24]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (6) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-44) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-28) := by lia
    rw [snv hn _ _ 6 hX (by norm_num), snv hn _ _ 4 hY (by norm_num), snv hn _ _ 20 hW (by norm_num)]; simp only [sv6, sv4, sv20]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (4) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-48) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-30) := by lia
    rw [snv hn _ _ 4 hX (by norm_num), snv hn _ _ 0 hY (by norm_num), snv hn _ _ 18 hW (by norm_num)]; simp only [sv4, sv0, sv18]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (44) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-18) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (0) := by lia
    rw [snv hn _ _ 44 hX (by norm_num), snv hn _ _ 30 hY (by norm_num), snv hn _ _ 0 hW (by norm_num)]; simp only [sv44, sv30, sv0]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (20) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-30) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-24) := by lia
    rw [snv hn _ _ 20 hX (by norm_num), snv hn _ _ 18 hY (by norm_num), snv hn _ _ 24 hW (by norm_num)]; simp only [sv20, sv18, sv24]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (52) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-24) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (6) := by lia
    rw [snv hn _ _ 4 hX (by norm_num), snv hn _ _ 24 hY (by norm_num), snv hn _ _ 6 hW (by norm_num)]; simp only [sv4, sv24, sv6]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (42) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-20) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-4) := by lia
    rw [snv hn _ _ 42 hX (by norm_num), snv hn _ _ 28 hY (by norm_num), snv hn _ _ 44 hW (by norm_num)]; simp only [sv42, sv28, sv44]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (28) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-24) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-18) := by lia
    rw [snv hn _ _ 28 hX (by norm_num), snv hn _ _ 24 hY (by norm_num), snv hn _ _ 30 hW (by norm_num)]; simp only [sv28, sv24, sv30]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (18) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-28) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-28) := by lia
    rw [snv hn _ _ 18 hX (by norm_num), snv hn _ _ 20 hY (by norm_num), snv hn _ _ 20 hW (by norm_num)]; simp only [sv18, sv20, sv20]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (54) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-28) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (4) := by lia
    rw [snv hn _ _ 6 hX (by norm_num), snv hn _ _ 20 hY (by norm_num), snv hn _ _ 4 hW (by norm_num)]; simp only [sv6, sv20, sv4]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (44) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-24) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-6) := by lia
    rw [snv hn _ _ 44 hX (by norm_num), snv hn _ _ 24 hY (by norm_num), snv hn _ _ 42 hW (by norm_num)]; simp only [sv44, sv24, sv42]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (30) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-20) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-20) := by lia
    rw [snv hn _ _ 30 hX (by norm_num), snv hn _ _ 28 hY (by norm_num), snv hn _ _ 28 hW (by norm_num)]; simp only [sv30, sv28, sv28]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (20) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-24) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-30) := by lia
    rw [snv hn _ _ 20 hX (by norm_num), snv hn _ _ 24 hY (by norm_num), snv hn _ _ 18 hW (by norm_num)]; simp only [sv20, sv24, sv18]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (52) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-30) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (0) := by lia
    rw [snv hn _ _ 4 hX (by norm_num), snv hn _ _ 18 hY (by norm_num), snv hn _ _ 0 hW (by norm_num)]; simp only [sv4, sv18, sv0]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (28) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-18) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-24) := by lia
    rw [snv hn _ _ 28 hX (by norm_num), snv hn _ _ 30 hY (by norm_num), snv hn _ _ 24 hW (by norm_num)]; simp only [sv28, sv30, sv24]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (18) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (4) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-44) := by lia
    rw [snv hn _ _ 18 hX (by norm_num), snv hn _ _ 4 hY (by norm_num), snv hn _ _ 4 hW (by norm_num)]; simp only [sv18, sv4, sv4]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (20) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (0) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-42) := by lia
    rw [snv hn _ _ 20 hX (by norm_num), snv hn _ _ 0 hY (by norm_num), snv hn _ _ 6 hW (by norm_num)]; simp only [sv20, sv0, sv6]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (20) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (6) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-48) := by lia
    rw [snv hn _ _ 20 hX (by norm_num), snv hn _ _ 6 hY (by norm_num), snv hn _ _ 0 hW (by norm_num)]; simp only [sv20, sv6, sv0]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (28) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-6) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-48) := by lia
    rw [snv hn _ _ 28 hX (by norm_num), snv hn _ _ 42 hY (by norm_num), snv hn _ _ 0 hW (by norm_num)]; simp only [sv28, sv42, sv0]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (28) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (0) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-54) := by lia
    rw [snv hn _ _ 28 hX (by norm_num), snv hn _ _ 0 hY (by norm_num), snv hn _ _ 42 hW (by norm_num)]; simp only [sv28, sv0, sv42]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (30) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-4) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-52) := by lia
    rw [snv hn _ _ 30 hX (by norm_num), snv hn _ _ 44 hY (by norm_num), snv hn _ _ 44 hW (by norm_num)]; simp only [sv30, sv44, sv44]
    nlinarith [s2]

def DD_fm {n : ℕ} (hn : 0 < n) (a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) (h : Fm n a b c) : DD n a b c := by
  rw [Fm_iff hn a b c ha hb hc] at h
  rw [DD]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; ring
  · have := snpm hn (8 * ((a : ℤ) + c - b))
    rw [h1, mul_zero] at this
    rw [h2, sn_shift hn]
    push_cast at this ⊢
    linarith

def DD_fwd {n : ℕ} (hn : 0 < n) (a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n)
    (hh : (h1 n a b ∧ h2 n a c) ∨ (h1 n b c ∧ h3 n b a) ∨ (h2 n c a ∧ h3 n c b)) (hD : DD n a b c) : Fm n a b c ∨ Sp n a b c := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  set X : ℤ := 8 * ((a : ℤ) + c - b) with hX
  set Y : ℤ := 8 * ((a : ℤ) - b - c) + n with hY
  set W : ℤ := 8 * ((c : ℤ) - b - a) - n with hW
  have hD' : sn n (X + n) + sn n (X - n) = sn n Y + sn n W := by rw [hX, hY, hW]; exact hD
  have hF : FF (E n 1) X Y W n 1 = 0 := by
    rw [FF_one, I_E hn, I_E hn, I_E hn, I_E hn]
    have : ((sn n (X + n) : ℝ) : ℂ) + (sn n (X - n) : ℝ) = (sn n Y : ℝ) + (sn n W : ℝ) := by exact_mod_cast hD'
    linear_combination 2 * Complex.I * this
  rcases classify n hn (E n 1) (E1_prim hn) X Y W hF with c1 | c1 | c1 | ⟨c1, c2, c3⟩
  · left
    have e1 := I_inj hn c1
    rw [Fm_iff hn a b c ha hb hc]
    left
    have e2 : sn n W = sn n (X - n) := by linarith
    exact ⟨e1, e2⟩
  · left
    have e1 := I_inj hn c1
    rw [Fm_iff hn a b c ha hb hc]
    right; left
    have e2 : sn n W = sn n (X + n) := by linarith
    exact ⟨e1, e2⟩
  · left
    have e1 : sn n X = 0 := by
      have := I_inj hn (x := X) (y := 0) (by rw [c1]; simp [I])
      rw [this]; simp [sn]
    rw [Fm_iff hn a b c ha hb hc]
    right; right
    refine ⟨e1, ?_⟩
    rw [sn_shift hn, ← hY, ← hW]
    have := snpm hn X
    rw [e1, mul_zero] at this
    linarith
  · have dv : ∀ Z : ℤ, (E n 1) ^ (48 * Z) = 1 → ∃ z : ℤ, 6 * Z = n * z := by
      intro Z hZ
      rw [E_zpow hn, show (1 : ℂ) = E n 0 by simp [E], E_eq_iff hn] at hZ
      obtain ⟨z, hz⟩ := hZ
      exact ⟨z, by linarith⟩
    obtain ⟨x, hx⟩ := dv X c1
    obtain ⟨y, hy⟩ := dv Y c2
    obtain ⟨w, hw⟩ := dv W c3
    have ka : 96 * (a : ℤ) = n * (x - w - 6) := by rw [hX, hW] at *; linarith
    have kb : 96 * (b : ℤ) = n * (-(y + w)) := by rw [hY, hW] at *; linarith
    have kc : 96 * (c : ℤ) = n * (x - y + 6) := by rw [hX, hY] at *; linarith
    have bd : ∀ (u : ℕ) (κ : ℤ), u < n → 96 * (u : ℤ) = n * κ → 0 ≤ κ ∧ κ < 96 := by
      intro u κ hu e
      have hu' : (u : ℤ) < n := by exact_mod_cast hu
      constructor <;> nlinarith
    obtain ⟨ba1, ba2⟩ := bd a _ ha ka
    obtain ⟨bb1, bb2⟩ := bd b _ hb kb
    obtain ⟨bc1, bc2⟩ := bd c _ hc kc
    obtain ⟨A, hA⟩ : ∃ A : ℕ, (A : ℤ) = x - w - 6 := ⟨(x - w - 6).toNat, by lia⟩
    obtain ⟨B, hB⟩ : ∃ B : ℕ, (B : ℤ) = -(y + w) := ⟨(-(y + w)).toNat, by lia⟩
    obtain ⟨C, hC⟩ : ∃ C : ℕ, (C : ℤ) = x - y + 6 := ⟨(x - y + 6).toNat, by lia⟩
    have nA : 96 * a = n * A := by have : ((96 * a : ℕ) : ℤ) = ((n * A : ℕ) : ℤ) := by push_cast; rw [hA]; exact ka
                                   exact_mod_cast this
    have nB : 96 * b = n * B := by have : ((96 * b : ℕ) : ℤ) = ((n * B : ℕ) : ℤ) := by push_cast; rw [hB]; exact kb
                                   exact_mod_cast this
    have nC : 96 * c = n * C := by have : ((96 * c : ℕ) : ℤ) = ((n * C : ℕ) : ℤ) := by push_cast; rw [hC]; exact kc
                                   exact_mod_cast this
    -- the relation mod p
    have rel : (om ^ (x + 6) - om ^ (-(x + 6))) + (om ^ (x - 6) - om ^ (-(x - 6))) =
        (om ^ y - om ^ (-y)) + (om ^ w - om ^ (-w)) := by
      have h1' := E_om hn (X + n) (x + 6) (by linarith)
      have h2' := E_om hn (X - n) (x - 6) (by linarith)
      have h3' := E_om hn (-(X + n)) (-(x + 6)) (by linarith)
      have h4' := E_om hn (-(X - n)) (-(x - 6)) (by linarith)
      have h5' := E_om hn Y y (by linarith)
      have h6' := E_om hn W w (by linarith)
      have h7' := E_om hn (-Y) (-y) (by linarith)
      have h8' := E_om hn (-W) (-w) (by linarith)
      rw [FF_one] at hF
      simp only [I, E_zpow hn] at hF
      rw [← h1', ← h2', ← h3', ← h4', ← h5', ← h6', ← h7', ← h8']
      rw [show -(X - (n : ℤ)) = -X + n by ring, show -(X + (n : ℤ)) = -X - n by ring] at *
      linear_combination hF
    obtain ⟨o1, o1'⟩ := om_nat (x + 6)
    obtain ⟨o2, o2'⟩ := om_nat (x - 6)
    obtain ⟨o3, o3'⟩ := om_nat y
    obtain ⟨o4, o4'⟩ := om_nat w
    rw [o1, o1', o2, o2', o3, o3', o4, o4'] at rel
    have md := modp' om_prim (toNat_lt _) (toNat_lt _) (toNat_lt _) (toNat_lt _) rel
    obtain ⟨x', hx'⟩ : ∃ x' : ℕ, (x' : ℤ) = x % 48 := ⟨(x % 48).toNat, by lia⟩
    obtain ⟨y', hy'⟩ : ∃ y' : ℕ, (y' : ℤ) = y % 48 := ⟨(y % 48).toNat, by lia⟩
    obtain ⟨w', hw'⟩ : ∃ w' : ℕ, (w' : ℤ) = w % 48 := ⟨(w % 48).toNat, by lia⟩
    have q1 : ((x + 6) % 48).toNat = (x' + 6) % 48 := by lia
    have q2 : ((x - 6) % 48).toNat = (x' + 42) % 48 := by lia
    have q3 : (y % 48).toNat = y' := by lia
    have q4 : (w % 48).toNat = w' := by lia
    rw [q1, q2, q3, q4] at md
    have hh' : (h1 96 A B ∧ h2 96 A C) ∨ (h1 96 B C ∧ h3 96 B A) ∨ (h2 96 C A ∧ h3 96 C B) := by
      rw [← h1_scale (by norm_num : 0 < 96) n A B hn, ← h2_scale (by norm_num : 0 < 96) n A C hn,
        ← h1_scale (by norm_num : 0 < 96) n B C hn, ← h3_scale (by norm_num : 0 < 96) n B A hn,
        ← h2_scale (by norm_num : 0 < 96) n C A hn, ← h3_scale (by norm_num : 0 < 96) n C B hn,
        ← nA, ← nB, ← nC, mul_comm n 96, h1_scale hn _ _ _ (by norm_num), h2_scale hn _ _ _ (by norm_num),
        h1_scale hn _ _ _ (by norm_num), h3_scale hn _ _ _ (by norm_num),
        h2_scale hn _ _ _ (by norm_num), h3_scale hn _ _ _ (by norm_num)]
      exact hh
    have r := chk_sound (x := x') (y := y') (w := w') (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) md
      (by lia) (by lia) (by lia) hh'
    rcases r with r | r
    · left
      rw [← Fm_scale (by norm_num : 0 < 96) n A B C hn, ← nA, ← nB, ← nC, mul_comm n 96, Fm_scale hn 96 a b c (by norm_num)] at r
      exact r
    · right
      exact ⟨(A, B, C), r, by rw [nA, mul_comm], by rw [nB, mul_comm], by rw [nC, mul_comm]⟩

def DD_iff_fs {n : ℕ} (hn : 0 < n) (a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n)
    (hh : (h1 n a b ∧ h2 n a c) ∨ (h1 n b c ∧ h3 n b a) ∨ (h2 n c a ∧ h3 n c b)) :
    DD n a b c ↔ Fm n a b c ∨ Sp n a b c :=
  ⟨DD_fwd hn a b c ha hb hc hh, fun h => h.elim (DD_fm hn a b c ha hb hc) (DD_sp hn a b c)⟩
end OMA.Aux338423
