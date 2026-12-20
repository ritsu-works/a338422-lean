/- Derived from lefttosolve2/open-math-agents (Apache-2.0).
   Original statement A338423 by @flash631, proof by @cdev9.
   Modified for A338422. See NOTICE for the file history. -/
import Classify
set_option maxHeartbeats 3000000
namespace OMA.Aux338423
open OMA.S_oeis_a338423

/-- number of l < n with A < 8 l < B -/
def cI (n A B : ℕ) : ℕ := min n ((B + 7) / 8) - (A / 8 + 1)
def b2n (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

def c1f (n k : ℕ) : ℕ :=
  if 8 * k < 3 * n then cI n (5 * n) (8 * k + 6 * n) + min n ((8 * k + 7 - 2 * n) / 8)
  else if 8 * k = 3 * n then 0
  else if 8 * k < 7 * n then
    (if 8 * k = 4 * n then cI n (3 * n) (5 * n) else if 8 * k = 5 * n then cI n (4 * n) (5 * n)
     else cI n (8 * k - 2 * n) (5 * n) - b2n (4 * n < 8 * k ∧ 8 * k < 5 * n ∧ n % 8 = 0)
       - b2n (5 * n < 8 * k ∧ 8 * k < 6 * n ∧ n % 2 = 0))
  else if 8 * k = 7 * n then 0
  else cI n (5 * n) (8 * k - 2 * n)

def c2f (n k : ℕ) : ℕ :=
  if k = 0 ∨ 8 * k = 4 * n then 0
  else if 8 * k < 4 * n then
    (if 8 * k = 3 * n then cI n (4 * n) (5 * n)
     else cI n (4 * n) (8 * k + 4 * n) - b2n (n < 8 * k ∧ 8 * k < 3 * n ∧ n % 8 = 0))
  else if 8 * k = 5 * n then cI n (3 * n) (4 * n)
  else cI n (8 * k - 4 * n) (4 * n) - b2n (5 * n < 8 * k ∧ 8 * k < 7 * n ∧ n % 8 = 0)

end OMA.Aux338423
namespace OMA.Aux338423
open OMA.S_oeis_a338423

def card_iv (n A B : ℕ) : ((Finset.range n).filter (fun l => A < 8 * l ∧ 8 * l < B)).card = cI n A B := by
  have : (Finset.range n).filter (fun l => A < 8 * l ∧ 8 * l < B) = Finset.Ico (A / 8 + 1) (min n ((B + 7) / 8)) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]; rfl

def card_lo (n C D : ℕ) : ((Finset.range n).filter (fun l => 8 * l + C < D)).card = min n ((D + 7 - C) / 8) := by
  have : (Finset.range n).filter (fun l => 8 * l + C < D) = Finset.range (min n ((D + 7 - C) / 8)) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

def card_iv_pt (n A B C : ℕ) :
    ((Finset.range n).filter (fun l => A < 8 * l ∧ 8 * l < B ∧ 8 * l ≠ C)).card =
      cI n A B - (if C % 8 = 0 ∧ A < C ∧ C < B ∧ C < 8 * n then 1 else 0) := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.range n).filter (fun l => A < 8 * l ∧ 8 * l < B))
    (fun l => 8 * l ≠ C)
  rw [Finset.filter_filter, Finset.filter_filter, card_iv] at h
  have e1 : (Finset.range n).filter (fun l => (A < 8 * l ∧ 8 * l < B) ∧ ¬ 8 * l ≠ C) =
      if C % 8 = 0 ∧ A < C ∧ C < B ∧ C < 8 * n then {C / 8} else ∅ := by
    ext l; split_ifs with h
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
  have e2 : (Finset.range n).filter (fun l => (A < 8 * l ∧ 8 * l < B) ∧ 8 * l ≠ C) =
      (Finset.range n).filter (fun l => A < 8 * l ∧ 8 * l < B ∧ 8 * l ≠ C) := by
    apply Finset.filter_congr; intro l _; exact and_assoc
  rw [e1, e2] at h
  split_ifs at h ⊢
  · rw [Finset.card_singleton] at h; omega
  · rw [Finset.card_empty] at h; omega

def card_or (n : ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ l, P l → ¬ Q l) :
    ((Finset.range n).filter (fun l => P l ∨ Q l)).card =
      ((Finset.range n).filter P).card + ((Finset.range n).filter Q).card := by
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter.2 (fun l _ hp hq => h l hp hq)

def fc {n : ℕ} {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ l, l < n → (P l ↔ Q l)) :
    (Finset.range n).filter P = (Finset.range n).filter Q :=
  Finset.filter_congr (fun l hl => h l (Finset.mem_range.1 hl))

def c1_card {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) : ((Finset.range n).filter (h1 n k)).card = c1f n k := by
  unfold c1f
  split_ifs with r1 r2 r3 r4 r5 r6
  · rw [fc (Q := fun l => (5 * n < 8 * l ∧ 8 * l < 8 * k + 6 * n) ∨ 8 * l + 2 * n < 8 * k)
      (fun l hl => by unfold h1; clear hk; omega),
      card_or _ _ _ (fun l h h' => by clear hk; omega), card_iv, card_lo]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro l _; unfold h1; clear hk; omega
  · rw [fc (Q := fun l => 3 * n < 8 * l ∧ 8 * l < 5 * n) (fun l hl => by unfold h1; clear hk; omega), card_iv]
  · rw [fc (Q := fun l => 4 * n < 8 * l ∧ 8 * l < 5 * n) (fun l hl => by unfold h1; clear hk; omega), card_iv]
  · by_cases q1 : 4 * n < 8 * k ∧ 8 * k < 5 * n
    · rw [fc (Q := fun l => 8 * k - 2 * n < 8 * l ∧ 8 * l < 5 * n ∧ 8 * l ≠ 3 * n) (fun l hl => by unfold h1; clear hk; omega),
        card_iv_pt]
      unfold b2n; split_ifs <;> omega
    by_cases q2 : 5 * n < 8 * k ∧ 8 * k < 6 * n
    · rw [fc (Q := fun l => 8 * k - 2 * n < 8 * l ∧ 8 * l < 5 * n ∧ 8 * l ≠ 4 * n) (fun l hl => by unfold h1; clear hk; omega),
        card_iv_pt]
      unfold b2n; split_ifs <;> omega
    · rw [fc (Q := fun l => 8 * k - 2 * n < 8 * l ∧ 8 * l < 5 * n) (fun l hl => by unfold h1; clear hk; omega), card_iv]
      unfold b2n; split_ifs <;> omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro l _; unfold h1; clear hk; omega
  · rw [fc (Q := fun l => 5 * n < 8 * l ∧ 8 * l < 8 * k - 2 * n) (fun l hl => by unfold h1; clear hk; omega), card_iv]

def c2_card {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) : ((Finset.range n).filter (h2 n k)).card = c2f n k := by
  unfold c2f
  split_ifs with r1 r2 r3 r4
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro l _; unfold h2; clear hk; omega
  · rw [fc (Q := fun l => 4 * n < 8 * l ∧ 8 * l < 5 * n) (fun l hl => by unfold h2; clear hk; omega), card_iv]
  · by_cases q : 8 * k < 3 * n
    · rw [fc (Q := fun l => 4 * n < 8 * l ∧ 8 * l < 8 * k + 4 * n ∧ 8 * l ≠ 5 * n) (fun l hl => by unfold h2; clear hk; omega),
        card_iv_pt]
      unfold b2n; split_ifs <;> omega
    · rw [fc (Q := fun l => 4 * n < 8 * l ∧ 8 * l < 8 * k + 4 * n) (fun l hl => by unfold h2; clear hk; omega), card_iv]
      unfold b2n; split_ifs <;> omega
  · rw [fc (Q := fun l => 3 * n < 8 * l ∧ 8 * l < 4 * n) (fun l hl => by unfold h2; clear hk; omega), card_iv]
  · by_cases q : 5 * n < 8 * k
    · rw [fc (Q := fun l => 8 * k - 4 * n < 8 * l ∧ 8 * l < 4 * n ∧ 8 * l ≠ 3 * n) (fun l hl => by unfold h2; clear hk; omega),
        card_iv_pt]
      unfold b2n; split_ifs <;> omega
    · rw [fc (Q := fun l => 8 * k - 4 * n < 8 * l ∧ 8 * l < 4 * n) (fun l hl => by unfold h2; clear hk; omega), card_iv]
      unfold b2n; split_ifs <;> omega

def ng_lt {n k : ℕ} (hn : 0 < n) (hk : k < n) : ng n k < n := by unfold ng; split_ifs <;> omega
def ng_ng {n k : ℕ} (hk : k < n) : ng n (ng n k) = k := by unfold ng; split_ifs <;> omega

def c3_card {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) : ((Finset.range n).filter (h3 n k)).card = c1f n (ng n k) := by
  rw [← c1_card hn (ng_lt hn hk)]
  apply Finset.card_nbij' (ng n) (ng n)
  · intro l hl
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hl ⊢
    exact ⟨ng_lt hn hl.1, hl.2⟩
  · intro l hl
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hl ⊢
    refine ⟨ng_lt hn hl.1, ?_⟩
    show h1 n (ng n k) (ng n (ng n l)); rw [ng_ng hl.1]; exact hl.2
  · intro l hl
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hl
    exact ng_ng hl.1
  · intro l hl
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hl
    exact ng_ng hl.1

end OMA.Aux338423
namespace OMA.Aux338423
open OMA.S_oeis_a338423

def XF1 (n k : ℕ) (x : ℕ × ℕ) : Prop := 2 * k = n ∧ x.1 + x.2 = n ∧ 3 * n < 8 * x.1 ∧ 8 * x.1 < 5 * n
def XF2 (n k : ℕ) (x : ℕ × ℕ) : Prop := 2 * x.1 = n ∧ 2 * x.2 = n ∧ 3 * n < 8 * k ∧ 8 * k < 5 * n ∧ 2 * k ≠ n
def XF3 (n k : ℕ) (x : ℕ × ℕ) : Prop := k = 0 ∧ x.1 + x.2 = n ∧ 5 * n < 8 * x.1 ∧ 8 * x.1 < 6 * n
def XF4 (n k : ℕ) (x : ℕ × ℕ) : Prop := 8 * x.1 = 8 * x.2 + 3 * n ∧ k + n = x.1 + x.2 ∧ 0 < k ∧ 8 * k < 3 * n ∧ 8 * k ≠ n
def XF5 (n k : ℕ) (x : ℕ × ℕ) : Prop := 8 * x.1 = 8 * x.2 + 3 * n ∧ k = x.1 + x.2 ∧ 5 * n < 8 * k ∧ 8 * k ≠ 7 * n
def XF6 (n k : ℕ) (x : ℕ × ℕ) : Prop := 8 * x.2 = 8 * x.1 + n ∧ 8 * k + 4 * n = 8 * x.1 + 8 * x.2 ∧ 3 * n < 8 * k ∧ 8 * k < 5 * n ∧ 2 * k ≠ n
def XF7 (n k : ℕ) (x : ℕ × ℕ) : Prop := 8 * k = 8 * x.1 + n ∧ 8 * x.2 = 8 * k + n ∧ 3 * n < 8 * k ∧ 8 * k < 5 * n ∧ 2 * k ≠ n
def XF8 (n k : ℕ) (x : ℕ × ℕ) : Prop := 8 * x.1 = 8 * k + 3 * n ∧ 8 * x.2 = 8 * k + n ∧ 2 * n < 8 * k ∧ 8 * k < 3 * n
def XF9 (n k : ℕ) (x : ℕ × ℕ) : Prop := 8 * k = 8 * x.1 + n ∧ 8 * k = 8 * x.2 + 3 * n ∧ 5 * n < 8 * k ∧ 8 * k < 6 * n
def XE (n k l p : ℕ) : Prop :=
  XF1 n k (l, p) ∨ XF2 n k (l, p) ∨ XF3 n k (l, p) ∨ XF4 n k (l, p) ∨ XF5 n k (l, p) ∨ XF6 n k (l, p) ∨
  XF7 n k (l, p) ∨ XF8 n k (l, p) ∨ XF9 n k (l, p)

instance (n k l p : ℕ) : Decidable (XE n k l p) := by
  unfold XE XF1 XF2 XF3 XF4 XF5 XF6 XF7 XF8 XF9; infer_instance
instance (n a b c : ℕ) : Decidable (Sp n a b c) := by unfold Sp; infer_instance

set_option maxHeartbeats 4000000 in
def XA1 {n k l p : ℕ} (hk : k < n) (hl : l < n) (hp : p < n) :
    (h1 n k l ∧ h3 n k p ∧ Fm n p k l) → XE n k l p := by
  rintro ⟨H1, H3, hF⟩
  unfold h3 ng at H3
  unfold h1 at H1 H3
  unfold XE XF1 XF2 XF3 XF4 XF5 XF6 XF7 XF8 XF9
  dsimp only
  rcases hF with ⟨(a|a)|a|a|a|a, (b|b)|b|b|b|b⟩ | ⟨(a|a)|a|a|a|a, (b|b)|b|b|b|b⟩ | ⟨a|a|a|a|a, (b|b)|b|b|b|b⟩ <;>
    split_ifs at H3 <;> (first | (exfalso; lia) | (left; lia) | (right; left; lia) | (right; right; left; lia) | (right; right; right; left; lia) | (right; right; right; right; left; lia) | (right; right; right; right; right; left; lia) | (right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; right; lia) | (by_cases e2k : 2 * k = n <;> (first | (exfalso; lia) | (left; lia) | (right; left; lia) | (right; right; left; lia) | (right; right; right; left; lia) | (right; right; right; right; left; lia) | (right; right; right; right; right; left; lia) | (right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; right; lia))))


def XA2 {n k l p : ℕ} (hk : k < n) (hl : l < n) (hp : p < n) (h : XE n k l p) :
    h1 n k l ∧ h3 n k p ∧ Fm n p k l := by
  unfold XE XF1 XF2 XF3 XF4 XF5 XF6 XF7 XF8 XF9 at h
  dsimp only at h
  refine ⟨?_, ?_, ?_⟩
  · unfold h1; rcases h with h|h|h|h|h|h|h|h|h <;> lia
  · unfold h3 ng h1; split_ifs <;> rcases h with h|h|h|h|h|h|h|h|h <;> first | lia | omega
  · unfold Fm; rcases h with h|h|h|h|h|h|h|h|h <;> lia

def XE_scale (n m k l p : ℕ) (hm : 0 < m) : XE (m * n) (m * k) (m * l) (m * p) ↔ XE n k l p := by
  simp only [XE, XF1, XF2, XF3, XF4, XF5, XF6, XF7, XF8, XF9, Nat.mul_left_comm _ m, ← Nat.mul_add,
    Nat.mul_lt_mul_left hm, Nat.mul_right_inj hm.ne', ne_eq, mul_eq_zero, hm.ne', false_or, Nat.mul_pos_iff_of_pos_left hm]

def SL_X : ∀ t ∈ SL, h1 96 t.2.1 t.2.2 ∧ h3 96 t.2.1 t.1 ∧ ¬ XE 96 t.2.1 t.2.2 t.1 := by
  unfold XE XF1 XF2 XF3 XF4 XF5 XF6 XF7 XF8 XF9; decide

def Sp_X {n : ℕ} (hn : 0 < n) {k l p : ℕ} (h : Sp n p k l) : h1 n k l ∧ h3 n k p ∧ ¬ XE n k l p := by
  obtain ⟨t, ht, ea, eb, ec⟩ := h
  obtain ⟨q1, q3, q4⟩ := SL_X t ht
  have e96 : (96 : ℕ) * n = n * 96 := Nat.mul_comm _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1_scale hn 96 k l (by norm_num), eb, ec, e96, Nat.mul_comm t.2.1, Nat.mul_comm t.2.2,
      h1_scale (by norm_num) n _ _ hn]; exact q1
  · rw [← h3_scale hn 96 k p (by norm_num), eb, ea, e96, Nat.mul_comm t.2.1, Nat.mul_comm t.1,
      h3_scale (by norm_num) n _ _ hn]; exact q3
  · rw [← XE_scale n 96 k l p (by norm_num), eb, ec, ea, e96, Nat.mul_comm t.2.1, Nat.mul_comm t.2.2,
      Nat.mul_comm t.1, XE_scale 96 n _ _ _ hn]; exact q4

def X13_eq {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) :
    X13 n k = (Finset.range n ×ˢ Finset.range n).filter (fun x => XE n k x.1 x.2 ∨ Sp n x.2 k x.1) := by
  classical
  ext ⟨l, p⟩
  simp only [X13, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨hl, H1⟩, hp, H3⟩, hD⟩
    refine ⟨⟨hl, hp⟩, ?_⟩
    rcases (DD_iff_fs hn p k l hp hk hl (Or.inr (Or.inl ⟨H1, H3⟩))).1 hD with h | h
    · exact Or.inl (XA1 hk hl hp ⟨H1, H3, h⟩)
    · exact Or.inr h
  · rintro ⟨⟨hl, hp⟩, h | h⟩
    · obtain ⟨H1, H3, hF⟩ := XA2 hk hl hp h
      exact ⟨⟨⟨hl, H1⟩, hp, H3⟩, (DD_iff_fs hn p k l hp hk hl (Or.inr (Or.inl ⟨H1, H3⟩))).2 (Or.inl hF)⟩
    · obtain ⟨H1, H3, -⟩ := Sp_X hn h
      exact ⟨⟨⟨hl, H1⟩, hp, H3⟩, (DD_iff_fs hn p k l hp hk hl (Or.inr (Or.inl ⟨H1, H3⟩))).2 (Or.inr h)⟩

def card_or2 {α : Type} [DecidableEq α] (s : Finset α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x ∈ s, P x → ¬ Q x) :
    (s.filter (fun x => P x ∨ Q x)).card = (s.filter P).card + (s.filter Q).card := by
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter.2 h

def card_pt (n a b : ℕ) (C : Prop) [Decidable C] (P : ℕ × ℕ → Prop) [DecidablePred P]
    (hP : ∀ x : ℕ × ℕ, x.1 < n → x.2 < n → (P x ↔ x.1 = a ∧ x.2 = b ∧ C)) :
    ((Finset.range n ×ˢ Finset.range n).filter P).card = if C ∧ a < n ∧ b < n then 1 else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨(a, b), ?_⟩
    ext ⟨l, p⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hl, hp⟩, hx⟩; exact ((hP (l, p) hl hp).1 hx).imp_right And.left
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨h.2.1, h.2.2⟩, (hP (l, p) h.2.1 h.2.2).2 ⟨rfl, rfl, h.1⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨l, p⟩ hx hP'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨rfl, rfl, hC⟩ := (hP (l, p) hx.1 hx.2).1 hP'
    exact h ⟨hC, hx.1, hx.2⟩

def card_line (n A B : ℕ) (C : Prop) [Decidable C] (P : ℕ × ℕ → Prop) [DecidablePred P]
    (hP : ∀ x : ℕ × ℕ, x.1 < n → x.2 < n → (P x ↔ C ∧ x.1 + x.2 = n ∧ A < 8 * x.1 ∧ 8 * x.1 < B)) :
    ((Finset.range n ×ˢ Finset.range n).filter P).card = if C then cI n A B else 0 := by
  split_ifs with hC
  · rw [← card_iv n A B]
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · rintro ⟨l, p⟩ hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
      have := (hP (l, p) hx.1.1 hx.1.2).1 hx.2
      exact ⟨hx.1.1, this.2.2⟩
    · rintro ⟨l, p⟩ hx ⟨l', p'⟩ hx' e
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx hx'
      have h1 := (hP (l, p) hx.1.1 hx.1.2).1 hx.2
      have h2 := (hP (l', p') hx'.1.1 hx'.1.2).1 hx'.2
      simp only at e h1 h2
      ext <;> simp only <;> lia
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_range] at hl
      refine ⟨(l, n - l), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      have hl0 : n - l < n := by lia
      exact ⟨⟨hl.1, hl0⟩, (hP (l, n - l) hl.1 hl0).2 ⟨hC, by simp only; lia, hl.2⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨l, p⟩ hx hP'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    exact hC ((hP (l, p) hx.1 hx.2).1 hP').1

instance (n k : ℕ) : DecidablePred (XF1 n k) := fun x => by unfold XF1; infer_instance
instance (n k : ℕ) : DecidablePred (XF2 n k) := fun x => by unfold XF2; infer_instance
instance (n k : ℕ) : DecidablePred (XF3 n k) := fun x => by unfold XF3; infer_instance
instance (n k : ℕ) : DecidablePred (XF4 n k) := fun x => by unfold XF4; infer_instance
instance (n k : ℕ) : DecidablePred (XF5 n k) := fun x => by unfold XF5; infer_instance
instance (n k : ℕ) : DecidablePred (XF6 n k) := fun x => by unfold XF6; infer_instance
instance (n k : ℕ) : DecidablePred (XF7 n k) := fun x => by unfold XF7; infer_instance
instance (n k : ℕ) : DecidablePred (XF8 n k) := fun x => by unfold XF8; infer_instance
instance (n k : ℕ) : DecidablePred (XF9 n k) := fun x => by unfold XF9; infer_instance

def xe (n k : ℕ) : ℕ :=
  (if 2 * k = n then cI n (3 * n) (5 * n) else 0) +
  (if (3 * n < 8 * k ∧ 8 * k < 5 * n ∧ 2 * k ≠ n ∧ n % 2 = 0) ∧ n / 2 < n ∧ n / 2 < n then 1 else 0) +
  (if k = 0 then cI n (5 * n) (6 * n) else 0) +
  (if (n % 8 = 0 ∧ (8 * k + 11 * n) % 16 = 0 ∧ 0 < k ∧ 8 * k < 3 * n ∧ 8 * k ≠ n) ∧ (8 * k + 11 * n) / 16 < n ∧ (8 * k + 5 * n) / 16 < n then 1 else 0) +
  (if (n % 8 = 0 ∧ (8 * k + 3 * n) % 16 = 0 ∧ 5 * n < 8 * k ∧ 8 * k ≠ 7 * n) ∧ (8 * k + 3 * n) / 16 < n ∧ (8 * k - 3 * n) / 16 < n then 1 else 0) +
  (if (n % 8 = 0 ∧ (8 * k + 3 * n) % 16 = 0 ∧ 3 * n < 8 * k ∧ 8 * k < 5 * n ∧ 2 * k ≠ n) ∧ (8 * k + 3 * n) / 16 < n ∧ (8 * k + 5 * n) / 16 < n then 1 else 0) +
  (if (n % 8 = 0 ∧ 3 * n < 8 * k ∧ 8 * k < 5 * n ∧ 2 * k ≠ n) ∧ (8 * k - n) / 8 < n ∧ (8 * k + n) / 8 < n then 1 else 0) +
  (if (n % 8 = 0 ∧ 2 * n < 8 * k ∧ 8 * k < 3 * n) ∧ (8 * k + 3 * n) / 8 < n ∧ (8 * k + n) / 8 < n then 1 else 0) +
  (if (n % 8 = 0 ∧ 5 * n < 8 * k ∧ 8 * k < 6 * n) ∧ (8 * k - n) / 8 < n ∧ (8 * k - 3 * n) / 8 < n then 1 else 0)

def XE_card (n k : ℕ) :
    ((Finset.range n ×ˢ Finset.range n).filter (fun x => XE n k x.1 x.2)).card = xe n k := by
  have d : ∀ x : ℕ × ℕ, XE n k x.1 x.2 ↔ XF1 n k x ∨ XF2 n k x ∨ XF3 n k x ∨ XF4 n k x ∨ XF5 n k x ∨
      XF6 n k x ∨ XF7 n k x ∨ XF8 n k x ∨ XF9 n k x := fun x => Iff.rfl
  simp only [d]
  unfold xe
  rw [card_or2 _ _ _ (by intro x _; unfold XF1 XF2 XF3 XF4 XF5 XF6 XF7 XF8 XF9; lia),
    card_or2 _ _ _ (by intro x _; unfold XF2 XF3 XF4 XF5 XF6 XF7 XF8 XF9; lia),
    card_or2 _ _ _ (by intro x _; unfold XF3 XF4 XF5 XF6 XF7 XF8 XF9; lia),
    card_or2 _ _ _ (by intro x _; unfold XF4 XF5 XF6 XF7 XF8 XF9; lia),
    card_or2 _ _ _ (by intro x _; unfold XF5 XF6 XF7 XF8 XF9; lia),
    card_or2 _ _ _ (by intro x _; unfold XF6 XF7 XF8 XF9; lia),
    card_or2 _ _ _ (by intro x _; unfold XF7 XF8 XF9; lia),
    card_or2 _ _ _ (by intro x _; unfold XF8 XF9; lia)]
  rw [card_line n (3 * n) (5 * n) (2 * k = n) _ (by intro x _ _; unfold XF1; lia),
    card_pt n (n / 2) (n / 2) (3 * n < 8 * k ∧ 8 * k < 5 * n ∧ 2 * k ≠ n ∧ n % 2 = 0) _ (by intro x _ _; unfold XF2; lia),
    card_line n (5 * n) (6 * n) (k = 0) _ (by intro x _ _; unfold XF3; lia),
    card_pt n ((8 * k + 11 * n) / 16) ((8 * k + 5 * n) / 16) (n % 8 = 0 ∧ (8 * k + 11 * n) % 16 = 0 ∧ 0 < k ∧ 8 * k < 3 * n ∧ 8 * k ≠ n) _ (by intro x _ _; unfold XF4; lia),
    card_pt n ((8 * k + 3 * n) / 16) ((8 * k - 3 * n) / 16) (n % 8 = 0 ∧ (8 * k + 3 * n) % 16 = 0 ∧ 5 * n < 8 * k ∧ 8 * k ≠ 7 * n) _ (by intro x _ _; unfold XF5; lia),
    card_pt n ((8 * k + 3 * n) / 16) ((8 * k + 5 * n) / 16) (n % 8 = 0 ∧ (8 * k + 3 * n) % 16 = 0 ∧ 3 * n < 8 * k ∧ 8 * k < 5 * n ∧ 2 * k ≠ n) _ (by intro x _ _; unfold XF6; lia),
    card_pt n ((8 * k - n) / 8) ((8 * k + n) / 8) (n % 8 = 0 ∧ 3 * n < 8 * k ∧ 8 * k < 5 * n ∧ 2 * k ≠ n) _ (by intro x _ _; unfold XF7; lia),
    card_pt n ((8 * k + 3 * n) / 8) ((8 * k + n) / 8) (n % 8 = 0 ∧ 2 * n < 8 * k ∧ 8 * k < 3 * n) _ (by intro x _ _; unfold XF8; lia),
    card_pt n ((8 * k - n) / 8) ((8 * k - 3 * n) / 8) (n % 8 = 0 ∧ 5 * n < 8 * k ∧ 8 * k < 6 * n) _ (by intro x _ _; unfold XF9; lia)]
  simp only [Nat.add_assoc]

def xcond (n k : ℕ) (t : ℕ × ℕ × ℕ) : Bool := 96 * k == t.2.1 * n && t.2.2 * n % 96 == 0 && t.1 * n % 96 == 0
def xsp (n k : ℕ) : ℕ := (SL.filter (xcond n k)).length

def SL_lt : ∀ t ∈ SL, t.1 < 96 ∧ t.2.1 < 96 ∧ t.2.2 < 96 := by decide
def SL_nd : SL.Nodup := by decide

def Sp_card {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ((Finset.range n ×ˢ Finset.range n).filter (fun x => Sp n x.2 k x.1)).card = xsp n k := by
  have e : (Finset.range n ×ˢ Finset.range n).filter (fun x => Sp n x.2 k x.1) =
      (SL.filter (xcond n k)).toFinset.image (fun t => (t.2.2 * n / 96, t.1 * n / 96)) := by
    ext ⟨l, p⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range, Finset.mem_image]
    simp only [List.mem_toFinset, List.mem_filter, Sp, xcond, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨-, t, ht, ea, eb, ec⟩
      exact ⟨t, ⟨ht, ⟨eb, by lia⟩, by lia⟩, by lia, by lia⟩
    · rintro ⟨t, ⟨ht, ⟨eb, ec⟩, ea⟩, rfl, rfl⟩
      obtain ⟨b1, -, b3⟩ := SL_lt t ht
      have : t.2.2 * n < 96 * n := Nat.mul_lt_mul_of_pos_right b3 hn
      have : t.1 * n < 96 * n := Nat.mul_lt_mul_of_pos_right b1 hn
      exact ⟨⟨by lia, by lia⟩, t, ht, by lia, eb, by lia⟩
  rw [e, Finset.card_image_of_injOn, List.toFinset_card_of_nodup (SL_nd.filter _)]
  · rfl
  · rintro ⟨a, b, c⟩ ht ⟨a', b', c'⟩ ht' h
    simp only [Finset.coe_image, List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter, xcond, Bool.and_eq_true,
      beq_iff_eq, Prod.mk.injEq] at ht ht' h
    have hb : b * n = b' * n := by lia
    have hc : c * n = c' * n := by lia
    have ha : a * n = a' * n := by lia
    rw [Nat.mul_right_cancel hn hb, Nat.mul_right_cancel hn hc, Nat.mul_right_cancel hn ha]

def xf (n k : ℕ) : ℕ := xe n k + xsp n k

def X13_card {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) : (X13 n k).card = xf n k := by
  classical
  rw [X13_eq hn hk, card_or2 _ _ _ (fun x _ hx hs => (Sp_X hn hs).2.2 hx), XE_card, Sp_card hn]
  rfl

end OMA.Aux338423
namespace OMA.Aux338423
open OMA.S_oeis_a338423

def UX (n k m : ℕ) : Prop :=
  (k + m = n ∧ 2 * n < 8 * k ∧ 8 * k < 6 * n ∧ 2 * k ≠ n ∧ 8 * k ≠ 3 * n ∧ 8 * k ≠ 5 * n ∧
      (n % 2 = 0 ∨ 8 * k < 3 * n ∨ 5 * n < 8 * k)) ∨
  (8 * m = 8 * k + 3 * n ∧ n < 8 * k ∧ 8 * k < 4 * n ∧ 8 * k ≠ 2 * n ∧ 8 * k ≠ 3 * n) ∨
  (8 * k = 8 * m + 3 * n ∧ 4 * n < 8 * k ∧ 8 * k < 7 * n ∧ 8 * k ≠ 5 * n ∧ 8 * k ≠ 6 * n) ∨
  (n % 8 = 0 ∧ 8 * m = 8 * k + 2 * n ∧ 2 * n < 8 * k ∧ 8 * k < 4 * n ∧ 8 * k ≠ 3 * n) ∨
  (n % 8 = 0 ∧ 8 * k = 8 * m + 2 * n ∧ 4 * n < 8 * k ∧ 8 * k < 6 * n ∧ 8 * k ≠ 5 * n) ∨
  (8 * m = 8 * k + n ∧ 3 * n < 8 * k ∧ 8 * k < 4 * n) ∨
  (8 * k = 8 * m + n ∧ 4 * n < 8 * k ∧ 8 * k < 5 * n) ∨
  (8 * m = 5 * n ∧ 3 * n < 8 * k ∧ 8 * k < 4 * n) ∨
  (8 * m = 3 * n ∧ 4 * n < 8 * k ∧ 8 * k < 5 * n)

set_option maxHeartbeats 4000000 in
def UA1 {n k m l : ℕ} (hk : k < n) (hm : m < n) (hl : l < n) (H2 : h2 n k m) (H1 : h1 n k l)
    (hF : Fm n k l m) : UX n k m := by
  unfold h1 at H1
  unfold h2 at H2
  unfold UX
  rcases hF with ⟨(a|a)|a|a|a|a, (b|b)|b|b|b|b⟩ | ⟨(a|a)|a|a|a|a, (b|b)|b|b|b|b⟩ | ⟨a|a|a|a|a, (b|b)|b|b|b|b⟩ <;>
    (first | (exfalso; lia) | (left; lia) | (right; left; lia) | (right; right; left; lia) | (right; right; right; left; lia) | (right; right; right; right; left; lia) | (right; right; right; right; right; left; lia) | (right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; right; lia) | (by_cases e2k : 2 * k = n <;> by_cases e3 : 8 * k < 3 * n <;> by_cases e5 : 5 * n < 8 * k <;> (first | (exfalso; lia) | (left; lia) | (right; left; lia) | (right; right; left; lia) | (right; right; right; left; lia) | (right; right; right; right; left; lia) | (right; right; right; right; right; left; lia) | (right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; right; lia))))

set_option maxHeartbeats 4000000 in
def UA2 {n k m p : ℕ} (hk : k < n) (hm : m < n) (hp : p < n) (H2 : h2 n k m) (H3 : h3 n k p)
    (hF : Fm n m p k) : UX n k m := by
  unfold h3 ng at H3
  unfold h1 at H3
  unfold h2 at H2
  unfold UX
  rcases hF with ⟨(a|a)|a|a|a|a, (b|b)|b|b|b|b⟩ | ⟨(a|a)|a|a|a|a, (b|b)|b|b|b|b⟩ | ⟨a|a|a|a|a, (b|b)|b|b|b|b⟩ <;>
    split_ifs at H3 <;> (first | (exfalso; lia) | (left; lia) | (right; left; lia) | (right; right; left; lia) | (right; right; right; left; lia) | (right; right; right; right; left; lia) | (right; right; right; right; right; left; lia) | (right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; right; lia) | (by_cases e2k : 2 * k = n <;> by_cases e3 : 8 * k < 3 * n <;> by_cases e5 : 5 * n < 8 * k <;> (first | (exfalso; lia) | (left; lia) | (right; left; lia) | (right; right; left; lia) | (right; right; right; left; lia) | (right; right; right; right; left; lia) | (right; right; right; right; right; left; lia) | (right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; right; lia))))


def h3_of {n k p k' p' : ℕ} (hk : 0 < k) (hp : 0 < p) (e1 : k + k' = n) (e2 : p + p' = n)
    (h : h1 n k' p') : h3 n k p := by
  unfold h3 ng
  rw [if_neg (by lia), if_neg (by lia), show n - k = k' by lia, show n - p = p' by lia]
  exact h

def h3_of0 {n k k' : ℕ} (hk : 0 < k) (e1 : k + k' = n) (h : h1 n k' 0) : h3 n k 0 := by
  unfold h3 ng
  rw [if_neg (by lia), if_pos rfl, show n - k = k' by lia]
  exact h

set_option maxHeartbeats 1000000 in
def UA3 {n k m : ℕ} (hk : k < n) (hm : m < n) (h : UX n k m) :
    h2 n k m ∧ ((∃ l, l < n ∧ h1 n k l ∧ Fm n k l m) ∨ (∃ p, p < n ∧ h3 n k p ∧ Fm n m p k)) := by
  unfold UX at h
  rcases h with h|h|h|h|h|h|h|h|h <;> refine ⟨by unfold h2; lia, ?_⟩ <;>
    obtain ⟨k', hk'⟩ : ∃ k', k + k' = n := ⟨n - k, by omega⟩
  · rcases Nat.lt_or_ge (8 * k) (3 * n) with r | r
    · exact Or.inl ⟨0, by lia, by unfold h1; lia, by unfold Fm; lia⟩
    rcases Nat.lt_or_ge (5 * n) (8 * k) with r' | r'
    · exact Or.inr ⟨0, by lia, h3_of0 (by lia) hk' (by unfold h1; lia), by unfold Fm; lia⟩
    · obtain ⟨w, hw⟩ : ∃ w, 2 * w = n := ⟨n / 2, by omega⟩
      exact Or.inl ⟨w, by lia, by unfold h1; lia, by unfold Fm; lia⟩
  · rcases Nat.lt_or_ge (16 * k) (5 * n) with r | r
    · obtain ⟨w, hw⟩ : ∃ w, 8 * w = 16 * k + 3 * n := ⟨(16 * k + 3 * n) / 8, by omega⟩
      exact Or.inl ⟨w, by lia, by unfold h1; lia, by unfold Fm; lia⟩
    · obtain ⟨w, hw⟩ : ∃ w, 8 * w + 5 * n = 16 * k := ⟨(16 * k - 5 * n) / 8, by omega⟩
      exact Or.inl ⟨w, by lia, by unfold h1; lia, by unfold Fm; lia⟩
  · rcases Nat.lt_trichotomy (16 * k) (11 * n) with r | r | r
    · obtain ⟨w, hw⟩ : ∃ w, 8 * w + 3 * n = 16 * k := ⟨(16 * k - 3 * n) / 8, by omega⟩
      obtain ⟨p', hp'⟩ : ∃ p', w + p' = n := ⟨n - w, by omega⟩
      exact Or.inr ⟨w, by lia, h3_of (by lia) (by lia) hk' hp' (by unfold h1; lia), by unfold Fm; lia⟩
    · exact Or.inr ⟨0, by lia, h3_of0 (by lia) hk' (by unfold h1; lia), by unfold Fm; lia⟩
    · obtain ⟨w, hw⟩ : ∃ w, 8 * w + 11 * n = 16 * k := ⟨(16 * k - 11 * n) / 8, by omega⟩
      obtain ⟨p', hp'⟩ : ∃ p', w + p' = n := ⟨n - w, by omega⟩
      exact Or.inr ⟨w, by lia, h3_of (by lia) (by lia) hk' hp' (by unfold h1; lia), by unfold Fm; lia⟩
  · obtain ⟨w, hw⟩ : ∃ w, 8 * w = 8 * k + n := ⟨k + n / 8, by omega⟩
    obtain ⟨p', hp'⟩ : ∃ p', w + p' = n := ⟨n - w, by omega⟩
    exact Or.inr ⟨w, by lia, h3_of (by lia) (by lia) hk' hp' (by unfold h1; lia), by unfold Fm; lia⟩
  · obtain ⟨w, hw⟩ : ∃ w, 8 * w + n = 8 * k := ⟨k - n / 8, by omega⟩
    exact Or.inl ⟨w, by lia, by unfold h1; lia, by unfold Fm; lia⟩
  · obtain ⟨w, hw⟩ : ∃ w, 8 * w + 3 * n = 16 * k := ⟨(16 * k - 3 * n) / 8, by omega⟩
    obtain ⟨p', hp'⟩ : ∃ p', w + p' = n := ⟨n - w, by omega⟩
    exact Or.inr ⟨w, by lia, h3_of (by lia) (by lia) hk' hp' (by unfold h1; lia), by unfold Fm; lia⟩
  · obtain ⟨w, hw⟩ : ∃ w, 8 * w + 5 * n = 16 * k := ⟨(16 * k - 5 * n) / 8, by omega⟩
    exact Or.inl ⟨w, by lia, by unfold h1; lia, by unfold Fm; lia⟩
  · obtain ⟨w, hw⟩ : ∃ w, 8 * w = 3 * n := ⟨3 * n / 8, by omega⟩
    exact Or.inl ⟨w, by lia, by unfold h1; lia, by unfold Fm; lia⟩
  · obtain ⟨w, hw⟩ : ∃ w, 8 * w = 5 * n := ⟨5 * n / 8, by omega⟩
    obtain ⟨p', hp'⟩ : ∃ p', w + p' = n := ⟨n - w, by omega⟩
    exact Or.inr ⟨w, by lia, h3_of (by lia) (by lia) hk' hp' (by unfold h1; lia), by unfold Fm; lia⟩

def UF0 (n k m : ℕ) : Prop :=
  k + m = n ∧ 2 * n < 8 * k ∧ 8 * k < 6 * n ∧ 2 * k ≠ n ∧ 8 * k ≠ 3 * n ∧ 8 * k ≠ 5 * n ∧
      (n % 2 = 0 ∨ 8 * k < 3 * n ∨ 5 * n < 8 * k)
instance (n k m : ℕ) : Decidable (UF0 n k m) := by unfold UF0; infer_instance
def UF1 (n k m : ℕ) : Prop :=
  8 * m = 8 * k + 3 * n ∧ n < 8 * k ∧ 8 * k < 4 * n ∧ 8 * k ≠ 2 * n ∧ 8 * k ≠ 3 * n ∧ 16 * k ≠ 5 * n
instance (n k m : ℕ) : Decidable (UF1 n k m) := by unfold UF1; infer_instance
def UF2 (n k m : ℕ) : Prop :=
  8 * k = 8 * m + 3 * n ∧ 4 * n < 8 * k ∧ 8 * k < 7 * n ∧ 8 * k ≠ 5 * n ∧ 8 * k ≠ 6 * n ∧ 16 * k ≠ 11 * n
instance (n k m : ℕ) : Decidable (UF2 n k m) := by unfold UF2; infer_instance
def UF3 (n k m : ℕ) : Prop :=
  n % 8 = 0 ∧ 8 * m = 8 * k + 2 * n ∧ 2 * n < 8 * k ∧ 8 * k < 4 * n ∧ 8 * k ≠ 3 * n
instance (n k m : ℕ) : Decidable (UF3 n k m) := by unfold UF3; infer_instance
def UF4 (n k m : ℕ) : Prop :=
  n % 8 = 0 ∧ 8 * k = 8 * m + 2 * n ∧ 4 * n < 8 * k ∧ 8 * k < 6 * n ∧ 8 * k ≠ 5 * n
instance (n k m : ℕ) : Decidable (UF4 n k m) := by unfold UF4; infer_instance
def UF5 (n k m : ℕ) : Prop :=
  8 * m = 8 * k + n ∧ 3 * n < 8 * k ∧ 8 * k < 4 * n ∧ 16 * k ≠ 7 * n
instance (n k m : ℕ) : Decidable (UF5 n k m) := by unfold UF5; infer_instance
def UF6 (n k m : ℕ) : Prop :=
  8 * k = 8 * m + n ∧ 4 * n < 8 * k ∧ 8 * k < 5 * n ∧ 16 * k ≠ 9 * n
instance (n k m : ℕ) : Decidable (UF6 n k m) := by unfold UF6; infer_instance
def UF7 (n k m : ℕ) : Prop :=
  8 * m = 5 * n ∧ 3 * n < 8 * k ∧ 8 * k < 4 * n
instance (n k m : ℕ) : Decidable (UF7 n k m) := by unfold UF7; infer_instance
def UF8 (n k m : ℕ) : Prop :=
  8 * m = 3 * n ∧ 4 * n < 8 * k ∧ 8 * k < 5 * n
instance (n k m : ℕ) : Decidable (UF8 n k m) := by unfold UF8; infer_instance
def UE (n k m : ℕ) : Prop :=
  UF0 n k m ∨ UF1 n k m ∨ UF2 n k m ∨ UF3 n k m ∨ UF4 n k m ∨ UF5 n k m ∨ UF6 n k m ∨ UF7 n k m ∨ UF8 n k m

instance (n k m : ℕ) : Decidable (UE n k m) := by unfold UE; infer_instance

def UE_of_UX {n k m : ℕ} (hk : k < n) (hm : m < n) (h : UX n k m) : UE n k m := by
  unfold UX at h
  unfold UE UF0 UF1 UF2 UF3 UF4 UF5 UF6 UF7 UF8
  rcases h with h|h|h|h|h|h|h|h|h
  · exact Or.inl h
  · by_cases e : 16 * k = 5 * n
    · left; lia
    · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, e⟩)
  · by_cases e : 16 * k = 11 * n
    · left; lia
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · by_cases e : 16 * k = 7 * n
    · left; lia
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2, e⟩)))))
  · by_cases e : 16 * k = 9 * n
    · left; lia
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2, e⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

def UX_of_UE {n k m : ℕ} (h : UE n k m) : UX n k m := by
  unfold UE UF0 UF1 UF2 UF3 UF4 UF5 UF6 UF7 UF8 at h
  unfold UX
  rcases h with h|h|h|h|h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

def LUQ : List (ℕ × ℕ × ℕ) := [(8, 50, 66), (8, 52, 72), (14, 56, 78), (20, 62, 42), (22, 52, 66), (26, 56, 42), (28, 56, 72), (28, 58, 78), (34, 76, 54), (38, 56, 54), (38, 68, 18), (40, 58, 42), (40, 68, 24), (40, 70, 54), (40, 82, 18), (44, 50, 54), (44, 74, 30), (44, 88, 24), (46, 52, 42), (46, 88, 30), (50, 8, 66), (50, 44, 54), (52, 8, 72), (52, 22, 66), (52, 46, 42), (56, 14, 78), (56, 26, 42), (56, 28, 72), (56, 38, 54), (58, 28, 78), (58, 40, 42), (62, 20, 42), (68, 38, 18), (68, 40, 24), (70, 40, 54), (74, 44, 30), (76, 34, 54), (82, 40, 18), (88, 44, 24), (88, 46, 30)]

def RQ (n k : ℕ) (q : ℕ × ℕ × ℕ) (m : ℕ) : Prop := 96 * k = q.1 * n ∧ 96 * m = q.2.1 * n ∧ ∃ l, 96 * l = q.2.2 * n

def SpQ (n k m : ℕ) : Prop := ∃ q ∈ LUQ, RQ n k q m

def UE_mul {j N x y : ℕ} (hj : 0 < j) (hN8 : N % 8 = 0) (hjN8 : (j * N) % 8 = 0) :
    UE (j * N) (j * x) (j * y) ↔ UE N x y := by
  have a1 : N % 2 = 0 := by omega
  have a2 : (j * N) % 2 = 0 := by omega
  unfold UE UF0 UF1 UF2 UF3 UF4 UF5 UF6 UF7 UF8
  simp only [hN8, hjN8, a1, a2, true_and, true_or, and_true, Nat.mul_left_comm _ j, ← Nat.mul_add,
    Nat.mul_lt_mul_left hj, Nat.mul_right_inj hj.ne', ne_eq]

def UE_tr {n k m x y : ℕ} (hn : 0 < n) (h8 : n % 8 = 0) (e1 : 96 * k = x * n) (e2 : 96 * m = y * n) :
    UE n k m ↔ UE 96 x y := by
  rw [← UE_mul (j := 96) (by norm_num) h8 (by omega), e1, e2, Nat.mul_comm 96 n, Nat.mul_comm x n, Nat.mul_comm y n,
    UE_mul hn (by norm_num) (by omega)]

def h1_tr {n k l x y : ℕ} (hn : 0 < n) (e1 : 96 * k = x * n) (e2 : 96 * l = y * n) : h1 n k l ↔ h1 96 x y := by
  rw [← h1_scale hn 96 k l (by norm_num), e1, e2, Nat.mul_comm 96 n, Nat.mul_comm x n, Nat.mul_comm y n,
    h1_scale (by norm_num : 0 < 96) n x y hn]
def h2_tr {n k l x y : ℕ} (hn : 0 < n) (e1 : 96 * k = x * n) (e2 : 96 * l = y * n) : h2 n k l ↔ h2 96 x y := by
  rw [← h2_scale hn 96 k l (by norm_num), e1, e2, Nat.mul_comm 96 n, Nat.mul_comm x n, Nat.mul_comm y n,
    h2_scale (by norm_num : 0 < 96) n x y hn]
def h3_tr {n k l x y : ℕ} (hn : 0 < n) (e1 : 96 * k = x * n) (e2 : 96 * l = y * n) : h3 n k l ↔ h3 96 x y := by
  rw [← h3_scale hn 96 k l (by norm_num), e1, e2, Nat.mul_comm 96 n, Nat.mul_comm x n, Nat.mul_comm y n,
    h3_scale (by norm_num : 0 < 96) n x y hn]

def n8_tab : ∀ c < 32, ∀ r < 32, c % 8 ≠ 0 → (c * r) % 32 = 0 → r % 8 = 0 := by decide

def n8_of {n a x : ℕ} (e : 96 * a = x * n) (hx : x % 8 ≠ 0) : n % 8 = 0 := by
  have k : ((x % 32) * (n % 32)) % 32 = 0 := by
    rw [← Nat.mul_mod, ← e]
    omega
  have := n8_tab (x % 32) (Nat.mod_lt _ (by norm_num)) (n % 32) (Nat.mod_lt _ (by norm_num)) (by omega) k
  omega

def SL_odd : ∀ t ∈ SL, t.1 % 8 ≠ 0 ∨ t.2.1 % 8 ≠ 0 ∨ t.2.2 % 8 ≠ 0 := by decide

def n8_SL {n a b c : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ SL) (e1 : 96 * a = t.1 * n) (e2 : 96 * b = t.2.1 * n)
    (e3 : 96 * c = t.2.2 * n) : n % 8 = 0 := by
  rcases SL_odd t ht with h | h | h
  · exact n8_of e1 h
  · exact n8_of e2 h
  · exact n8_of e3 h

def UE_up {n k m : ℕ} (h : UE n k m) : UE (96 * n) (96 * k) (96 * m) := by
  have a1 : (96 * n) % 8 = 0 := by omega
  have a2 : (96 * n) % 2 = 0 := by omega
  unfold UE UF0 UF1 UF2 UF3 UF4 UF5 UF6 UF7 UF8 at *
  simp only [a1, a2, true_and, true_or, and_true, Nat.mul_left_comm _ 96, ← Nat.mul_add,
    Nat.mul_lt_mul_left (show 0 < 96 by norm_num), Nat.mul_right_inj (show 96 ≠ 0 by norm_num), ne_eq]
  rcases h with h|h|h|h|h|h|h|h|h
  · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h.2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.2))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

def SL_U1 : ∀ t ∈ SL, h1 96 t.1 t.2.1 → h2 96 t.1 t.2.2 → UE 96 t.1 t.2.2 ∨ (t.1, t.2.2, t.2.1) ∈ LUQ := by
  decide
def SL_U2 : ∀ t ∈ SL, h3 96 t.2.2 t.2.1 → h2 96 t.2.2 t.1 → UE 96 t.2.2 t.1 ∨ (t.2.2, t.1, t.2.1) ∈ LUQ := by
  decide
def LUQ_back : ∀ q ∈ LUQ, ((h1 96 q.1 q.2.2 ∧ h2 96 q.1 q.2.1 ∧ (q.1, q.2.2, q.2.1) ∈ SL) ∨
    (h3 96 q.1 q.2.2 ∧ h2 96 q.1 q.2.1 ∧ (q.2.1, q.2.2, q.1) ∈ SL)) ∧ q.2.2 < 96 ∧ ¬ UE 96 q.1 q.2.1 := by
  decide

def SpU1 {n k l m : ℕ} (hn : 0 < n) (H1 : h1 n k l) (H2 : h2 n k m)
    (hS : Sp n k l m) : UE n k m ∨ SpQ n k m := by
  obtain ⟨t, ht, e1, e2, e3⟩ := hS
  have h8 := n8_SL ht e1 e2 e3
  rcases SL_U1 t ht ((h1_tr hn e1 e2).1 H1) ((h2_tr hn e1 e3).1 H2) with hU | hq
  · exact Or.inl ((UE_tr hn h8 e1 e3).2 hU)
  · exact Or.inr ⟨_, hq, e1, e3, l, e2⟩

def SpU2 {n k p m : ℕ} (hn : 0 < n) (H3 : h3 n k p) (H2 : h2 n k m)
    (hS : Sp n m p k) : UE n k m ∨ SpQ n k m := by
  obtain ⟨t, ht, e1, e2, e3⟩ := hS
  have h8 := n8_SL ht e1 e2 e3
  rcases SL_U2 t ht ((h3_tr hn e3 e2).1 H3) ((h2_tr hn e3 e1).1 H2) with hU | hq
  · exact Or.inl ((UE_tr hn h8 e3 e1).2 hU)
  · exact Or.inr ⟨_, hq, e3, e1, p, e2⟩

def SpQ_bwd {n k m : ℕ} (hn : 0 < n) (h : SpQ n k m) :
    h2 n k m ∧ ((∃ l, l < n ∧ h1 n k l ∧ Sp n k l m) ∨ (∃ p, p < n ∧ h3 n k p ∧ Sp n m p k)) := by
  obtain ⟨q, hq, e1, e2, l, e3⟩ := h
  obtain ⟨hb, hz, -⟩ := LUQ_back q hq
  have hl : l < n := by
    have : q.2.2 * n < 96 * n := Nat.mul_lt_mul_of_pos_right hz hn
    lia
  rcases hb with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · exact ⟨(h2_tr hn e1 e2).2 a2, Or.inl ⟨l, hl, (h1_tr hn e1 e3).2 a1, _, a3, e1, e3, e2⟩⟩
  · exact ⟨(h2_tr hn e1 e2).2 a2, Or.inr ⟨l, hl, (h3_tr hn e1 e3).2 a1, _, a3, e2, e3, e1⟩⟩

def SpQ_nUE {n k m : ℕ} (hn : 0 < n) (h : SpQ n k m) : ¬ UE n k m := by
  obtain ⟨q, hq, e1, e2, l, e3⟩ := h
  intro hU
  have h := UE_up hU
  rw [e1, e2, Nat.mul_comm 96 n, Nat.mul_comm q.1 n, Nat.mul_comm q.2.1 n, UE_mul hn (by norm_num) (by omega)] at h
  exact (LUQ_back q hq).2.2 h

open Classical in
def U2_eq {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    U2 n k = (Finset.range n).filter (fun m => UE n k m ∨ SpQ n k m) := by
  ext m
  simp only [U2, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨hm, H2⟩, ⟨l, ⟨hl, H1⟩, hD⟩ | ⟨p, ⟨hp, H3⟩, hD⟩⟩
    · rw [DD_iff_fs hn k l m hk hl hm (Or.inl ⟨H1, H2⟩)] at hD
      rcases hD with hF | hS
      · exact ⟨hm, Or.inl (UE_of_UX hk hm (UA1 hk hm hl H2 H1 hF))⟩
      · exact ⟨hm, SpU1 hn H1 H2 hS⟩
    · rw [DD_iff_fs hn m p k hm hp hk (Or.inr (Or.inr ⟨H2, H3⟩))] at hD
      rcases hD with hF | hS
      · exact ⟨hm, Or.inl (UE_of_UX hk hm (UA2 hk hm hp H2 H3 hF))⟩
      · exact ⟨hm, SpU2 hn H3 H2 hS⟩
  · rintro ⟨hm, hU | hS⟩
    · obtain ⟨H2, ⟨l, hl, H1, hF⟩ | ⟨p, hp, H3, hF⟩⟩ := UA3 hk hm (UX_of_UE hU)
      · exact ⟨⟨hm, H2⟩, Or.inl ⟨l, ⟨hl, H1⟩, (DD_iff_fs hn k l m hk hl hm (Or.inl ⟨H1, H2⟩)).2 (Or.inl hF)⟩⟩
      · exact ⟨⟨hm, H2⟩, Or.inr ⟨p, ⟨hp, H3⟩, (DD_iff_fs hn m p k hm hp hk (Or.inr (Or.inr ⟨H2, H3⟩))).2 (Or.inl hF)⟩⟩
    · obtain ⟨H2, ⟨l, hl, H1, hS'⟩ | ⟨p, hp, H3, hS'⟩⟩ := SpQ_bwd hn hS
      · exact ⟨⟨hm, H2⟩, Or.inl ⟨l, ⟨hl, H1⟩, (DD_iff_fs hn k l m hk hl hm (Or.inl ⟨H1, H2⟩)).2 (Or.inr hS')⟩⟩
      · exact ⟨⟨hm, H2⟩, Or.inr ⟨p, ⟨hp, H3⟩, (DD_iff_fs hn m p k hm hp hk (Or.inr (Or.inr ⟨H2, H3⟩))).2 (Or.inr hS')⟩⟩

def card_orU {n : ℕ} {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    {i3 : DecidablePred (fun m => P m ∨ Q m)} (h : ∀ m, P m → ¬ Q m) :
    (@Finset.filter _ (fun m => P m ∨ Q m) i3 (Finset.range n)).card =
      ((Finset.range n).filter P).card + ((Finset.range n).filter Q).card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 (fun m h1 h2 => h m (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2))]
  congr 1
  ext m
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

def card_orU' {n a b : ℕ} {P Q : ℕ → Prop} [i1 : DecidablePred P] [i2 : DecidablePred Q]
    {i3 : DecidablePred (fun m => P m ∨ Q m)} (h : ∀ m, P m → ¬ Q m)
    (ha : (@Finset.filter _ P i1 (Finset.range n)).card = a) (hb : (@Finset.filter _ Q i2 (Finset.range n)).card = b) :
    (@Finset.filter _ (fun m => P m ∨ Q m) i3 (Finset.range n)).card = a + b := by
  rw [← ha, ← hb, ← Finset.card_union_of_disjoint (Finset.disjoint_left.2 (fun m h1 h2 => h m (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2))]
  congr 1
  ext m
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

def card_ptU {n a : ℕ} {P : ℕ → Prop} {iP : DecidablePred P} {C : Prop} [Decidable C]
    (h : ∀ m, m < n → (P m ↔ m = a ∧ C)) : ((Finset.range n).filter P).card = if C ∧ a < n then 1 else 0 := by
  split_ifs with hc
  · rw [Finset.card_eq_one]
    refine ⟨a, ?_⟩
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hp⟩; exact ((h m hm).1 hp).1
    · intro hma; rw [hma]; exact ⟨hc.2, (h a hc.2).2 ⟨rfl, hc.1⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m hm hp
    rw [Finset.mem_range] at hm
    obtain ⟨rfl, hC⟩ := (h m hm).1 hp
    exact hc ⟨hC, hm⟩

def ue (n k : ℕ) : ℕ :=
  (if (2 * n < 8 * k ∧ 8 * k < 6 * n ∧ 2 * k ≠ n ∧ 8 * k ≠ 3 * n ∧ 8 * k ≠ 5 * n ∧ (n % 2 = 0 ∨ 8 * k < 3 * n ∨ 5 * n < 8 * k)) ∧ n - k < n then 1 else 0) +
  ((if (n % 8 = 0 ∧ n < 8 * k ∧ 8 * k < 4 * n ∧ 8 * k ≠ 2 * n ∧ 8 * k ≠ 3 * n ∧ 16 * k ≠ 5 * n) ∧ k + 3 * (n / 8) < n then 1 else 0) +
  ((if (n % 8 = 0 ∧ 4 * n < 8 * k ∧ 8 * k < 7 * n ∧ 8 * k ≠ 5 * n ∧ 8 * k ≠ 6 * n ∧ 16 * k ≠ 11 * n) ∧ k - 3 * (n / 8) < n then 1 else 0) +
  ((if (n % 8 = 0 ∧ 2 * n < 8 * k ∧ 8 * k < 4 * n ∧ 8 * k ≠ 3 * n) ∧ k + 2 * (n / 8) < n then 1 else 0) +
  ((if (n % 8 = 0 ∧ 4 * n < 8 * k ∧ 8 * k < 6 * n ∧ 8 * k ≠ 5 * n) ∧ k - 2 * (n / 8) < n then 1 else 0) +
  ((if (n % 8 = 0 ∧ 3 * n < 8 * k ∧ 8 * k < 4 * n ∧ 16 * k ≠ 7 * n) ∧ k + n / 8 < n then 1 else 0) +
  ((if (n % 8 = 0 ∧ 4 * n < 8 * k ∧ 8 * k < 5 * n ∧ 16 * k ≠ 9 * n) ∧ k - n / 8 < n then 1 else 0) +
  ((if (n % 8 = 0 ∧ 3 * n < 8 * k ∧ 8 * k < 4 * n) ∧ 5 * (n / 8) < n then 1 else 0) +
  ((if (n % 8 = 0 ∧ 4 * n < 8 * k ∧ 8 * k < 5 * n) ∧ 3 * (n / 8) < n then 1 else 0)))))))))

def ue_card {n k : ℕ} (hk : k < n) : ((Finset.range n).filter (fun m => UE n k m)).card = ue n k :=
  (card_orU' (fun m a b => by unfold UF0 UF1 UF2 UF3 UF4 UF5 UF6 UF7 UF8 at *; first | lia | omega) (card_ptU (P := UF0 n k) (C := 2 * n < 8 * k ∧ 8 * k < 6 * n ∧ 2 * k ≠ n ∧ 8 * k ≠ 3 * n ∧ 8 * k ≠ 5 * n ∧ (n % 2 = 0 ∨ 8 * k < 3 * n ∨ 5 * n < 8 * k)) (a := n - k) (fun m _ => by unfold UF0; omega))
    (card_orU' (fun m a b => by unfold UF1 UF2 UF3 UF4 UF5 UF6 UF7 UF8 at *; first | lia | omega) (card_ptU (P := UF1 n k) (C := n % 8 = 0 ∧ n < 8 * k ∧ 8 * k < 4 * n ∧ 8 * k ≠ 2 * n ∧ 8 * k ≠ 3 * n ∧ 16 * k ≠ 5 * n) (a := k + 3 * (n / 8)) (fun m _ => by unfold UF1; omega))
    (card_orU' (fun m a b => by unfold UF2 UF3 UF4 UF5 UF6 UF7 UF8 at *; first | lia | omega) (card_ptU (P := UF2 n k) (C := n % 8 = 0 ∧ 4 * n < 8 * k ∧ 8 * k < 7 * n ∧ 8 * k ≠ 5 * n ∧ 8 * k ≠ 6 * n ∧ 16 * k ≠ 11 * n) (a := k - 3 * (n / 8)) (fun m _ => by unfold UF2; omega))
    (card_orU' (fun m a b => by unfold UF3 UF4 UF5 UF6 UF7 UF8 at *; first | lia | omega) (card_ptU (P := UF3 n k) (C := n % 8 = 0 ∧ 2 * n < 8 * k ∧ 8 * k < 4 * n ∧ 8 * k ≠ 3 * n) (a := k + 2 * (n / 8)) (fun m _ => by unfold UF3; omega))
    (card_orU' (fun m a b => by unfold UF4 UF5 UF6 UF7 UF8 at *; first | lia | omega) (card_ptU (P := UF4 n k) (C := n % 8 = 0 ∧ 4 * n < 8 * k ∧ 8 * k < 6 * n ∧ 8 * k ≠ 5 * n) (a := k - 2 * (n / 8)) (fun m _ => by unfold UF4; omega))
    (card_orU' (fun m a b => by unfold UF5 UF6 UF7 UF8 at *; first | lia | omega) (card_ptU (P := UF5 n k) (C := n % 8 = 0 ∧ 3 * n < 8 * k ∧ 8 * k < 4 * n ∧ 16 * k ≠ 7 * n) (a := k + n / 8) (fun m _ => by unfold UF5; omega))
    (card_orU' (fun m a b => by unfold UF6 UF7 UF8 at *; first | lia | omega) (card_ptU (P := UF6 n k) (C := n % 8 = 0 ∧ 4 * n < 8 * k ∧ 8 * k < 5 * n ∧ 16 * k ≠ 9 * n) (a := k - n / 8) (fun m _ => by unfold UF6; omega))
    (card_orU' (fun m a b => by unfold UF7 UF8 at *; first | lia | omega) (card_ptU (P := UF7 n k) (C := n % 8 = 0 ∧ 3 * n < 8 * k ∧ 8 * k < 4 * n) (a := 5 * (n / 8)) (fun m _ => by unfold UF7; omega))
    (card_ptU (P := UF8 n k) (C := n % 8 = 0 ∧ 4 * n < 8 * k ∧ 8 * k < 5 * n) (a := 3 * (n / 8)) (fun m _ => by unfold UF8; omega))))))))))

open Classical in
def card_RQ {n k : ℕ} (hn : 0 < n) (q : ℕ × ℕ × ℕ) (hq : q.2.1 < 96) :
    ((Finset.range n).filter (RQ n k q)).card =
      if 96 * k = q.1 * n ∧ q.2.1 * n % 96 = 0 ∧ q.2.2 * n % 96 = 0 then 1 else 0 := by
  obtain ⟨x, y, z⟩ := q
  dsimp only at hq ⊢
  have hlt : y * n / 96 < n := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]
    exact Nat.mul_lt_mul_of_pos_right hq hn |>.trans_eq (by ring)
  rw [card_ptU (a := y * n / 96) (C := 96 * k = x * n ∧ y * n % 96 = 0 ∧ z * n % 96 = 0)]
  · simp only [hlt, and_true]
  · intro m _
    unfold RQ
    dsimp only
    constructor
    · rintro ⟨a, b, l, c⟩; refine ⟨by omega, a, by omega, by omega⟩
    · rintro ⟨rfl, a, b, c⟩; exact ⟨a, by omega, z * n / 96, by omega⟩

open Classical in
def card_exL {n k : ℕ} (hn : 0 < n) (L : List (ℕ × ℕ × ℕ))
    (hP : L.Pairwise (fun q q' => (q.1, q.2.1) ≠ (q'.1, q'.2.1))) :
    ((Finset.range n).filter (fun m => ∃ q ∈ L, RQ n k q m)).card =
      (L.map (fun q => ((Finset.range n).filter (RQ n k q)).card)).sum := by
  induction L with
  | nil => simp
  | cons q L ih =>
    rw [List.pairwise_cons] at hP
    simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons]
    rw [card_or n _ _ ?_, ih hP.2]
    rintro m ⟨a1, a2, _⟩ ⟨q', hq', b1, b2, _⟩
    apply hP.1 q' hq'
    have e1 : q.1 = q'.1 := Nat.eq_of_mul_eq_mul_right hn (a1.symm.trans b1)
    have e2 : q.2.1 = q'.2.1 := Nat.eq_of_mul_eq_mul_right hn (a2.symm.trans b2)
    rw [e1, e2]

def usp (n k : ℕ) : ℕ :=
  if 96 * k % n = 0 then
    (LUQ.map (fun q => if 96 * k = q.1 * n ∧ q.2.1 * n % 96 = 0 ∧ q.2.2 * n % 96 = 0 then 1 else 0)).sum
  else 0

def uf (n k : ℕ) : ℕ := ue n k + usp n k

open Classical in
def usp_card {n k : ℕ} (hn : 0 < n) : ((Finset.range n).filter (fun m => SpQ n k m)).card = usp n k := by
  have hb : ∀ q ∈ LUQ, q.2.1 < 96 := by decide
  have e := card_exL (k := k) hn LUQ (by decide)
  rw [List.map_congr_left (fun q hq => card_RQ (k := k) hn q (hb q hq))] at e
  unfold SpQ
  refine (Eq.trans (by congr 1; ext m; simp only [Finset.mem_filter]) e).trans ?_
  rw [usp]
  split_ifs with h
  · rfl
  · apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨q, _, rfl⟩ := hx
    rw [if_neg]
    rintro ⟨e, _, _⟩
    apply h
    rw [e]; exact Nat.mul_mod_left _ _

open Classical in
def U2_card {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) : (U2 n k).card = uf n k := by
  rw [U2_eq hn hk]
  exact card_orU' (fun m hU hS => SpQ_nUE hn hS hU) (ue_card hk) (usp_card hn)

end OMA.Aux338423
namespace OMA.Aux338423
open OMA.S_oeis_a338423

def wt (n k : ℕ) : ℕ := if 8 * k = 5 * n then 0 else if 2 * k = n then 2 else 4
def ub (n k : ℕ) : ℕ := if 8 * k ≠ 3 * n ∧ 8 * k ≠ 4 * n ∧ 8 * k ≠ 5 * n then 1 else 0

def edge_sum {n : ℕ} (hn : 0 < n) :
    edgeCount n = ∑ k ∈ Finset.range n, (wt n k * ((PP n k).card + 1) + wt n k * ub n k) := by
  classical
  have hP : ∀ (j : Fin 4) (k : Fin n), ((fun r : Fin 4 × Fin n => PP n r.2.val) (j, k) : Set ℝ) = PT j k := by
    intro j k; rw [PT_rot hn j k]; exact PP_PT hn k
  rw [edgeCount_eq (hpart_thm hn) (hover_thm hn) (fun r : Fin 4 × Fin n => PP n r.2.val) hP, Finset.card_filter, ← Finset.sum_add_distrib,
    Fintype.sum_prod_type_right, ← Fin.sum_univ_eq_sum_range (fun k => wt n k * ((PP n k).card + 1) + wt n k * ub n k)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Fin.sum_univ_four, kept, Unb_iff hn, wt, ub]
  have : ((0 : Fin 4) : ℕ) = 0 := rfl
  have : ((1 : Fin 4) : ℕ) = 1 := rfl
  have : ((2 : Fin 4) : ℕ) = 2 := rfl
  have : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [*]
  generalize (PP n ↑k).card = c
  by_cases a : 8 * (k : ℕ) = 5 * n <;> by_cases b : 2 * (k : ℕ) = n <;>
    by_cases u : (8 * (k : ℕ) ≠ 3 * n ∧ 8 * (k : ℕ) ≠ 4 * n ∧ 8 * (k : ℕ) ≠ 5 * n) <;> simp [a, b, u] <;> lia

end OMA.Aux338423
namespace OMA.Aux338423
open OMA.S_oeis_a338423

/-! kernel-friendly copies (Bool conditions) -/
def bn (b : Bool) : ℕ := cond b 1 0
def mnF (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
def cIF (n A B : ℕ) : ℕ := mnF n ((B + 7) / 8) - (A / 8 + 1)

def c1a (n k : ℕ) : ℕ := cIF n (5 * n) (8 * k + 6 * n) + mnF n ((8 * k + 7 - 2 * n) / 8)
def c1m (n k : ℕ) : ℕ :=
  cond (Nat.beq (8 * k) (4 * n)) (cIF n (3 * n) (5 * n)) (cond (Nat.beq (8 * k) (5 * n)) (cIF n (4 * n) (5 * n))
     (cIF n (8 * k - 2 * n) (5 * n) - bn (Nat.blt (4 * n) (8 * k) && Nat.blt (8 * k) (5 * n) && Nat.beq (n % 8) 0)
       - bn (Nat.blt (5 * n) (8 * k) && Nat.blt (8 * k) (6 * n) && Nat.beq (n % 2) 0)))
def c1t (n k : ℕ) : ℕ := cond (Nat.beq (8 * k) (7 * n)) 0 (cIF n (5 * n) (8 * k - 2 * n))
def c1r (n k : ℕ) : ℕ := cond (Nat.beq (8 * k) (3 * n)) 0 (cond (Nat.blt (8 * k) (7 * n)) (c1m n k) (c1t n k))
def c1F (n k : ℕ) : ℕ := cond (Nat.blt (8 * k) (3 * n)) (c1a n k) (c1r n k)

def c2l (n k : ℕ) : ℕ :=
  cond (Nat.beq (8 * k) (3 * n)) (cIF n (4 * n) (5 * n))
     (cIF n (4 * n) (8 * k + 4 * n) - bn (Nat.blt n (8 * k) && Nat.blt (8 * k) (3 * n) && Nat.beq (n % 8) 0))
def c2h (n k : ℕ) : ℕ :=
  cond (Nat.beq (8 * k) (5 * n)) (cIF n (3 * n) (4 * n))
    (cIF n (8 * k - 4 * n) (4 * n) - bn (Nat.blt (5 * n) (8 * k) && Nat.blt (8 * k) (7 * n) && Nat.beq (n % 8) 0))
def c2F (n k : ℕ) : ℕ :=
  cond (Nat.beq k 0 || Nat.beq (8 * k) (4 * n)) 0 (cond (Nat.blt (8 * k) (4 * n)) (c2l n k) (c2h n k))

def ngF (n k : ℕ) : ℕ := cond (Nat.beq k 0) 0 (n - k)

def xeA (n k : ℕ) : ℕ :=
  cond (Nat.beq (2 * k) n) (cIF n (3 * n) (5 * n)) 0 +
  bn ((Nat.blt (3 * n) (8 * k) && Nat.blt (8 * k) (5 * n) && !Nat.beq (2 * k) n && Nat.beq (n % 2) 0) && Nat.blt (n / 2) n && Nat.blt (n / 2) n) +
  cond (Nat.beq k 0) (cIF n (5 * n) (6 * n)) 0

def xeB (n k : ℕ) : ℕ :=
  bn ((Nat.beq (n % 8) 0 && Nat.beq ((8 * k + 11 * n) % 16) 0 && Nat.blt 0 k && Nat.blt (8 * k) (3 * n) && !Nat.beq (8 * k) n) && Nat.blt ((8 * k + 11 * n) / 16) n && Nat.blt ((8 * k + 5 * n) / 16) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.beq ((8 * k + 3 * n) % 16) 0 && Nat.blt (5 * n) (8 * k) && !Nat.beq (8 * k) (7 * n)) && Nat.blt ((8 * k + 3 * n) / 16) n && Nat.blt ((8 * k - 3 * n) / 16) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.beq ((8 * k + 3 * n) % 16) 0 && Nat.blt (3 * n) (8 * k) && Nat.blt (8 * k) (5 * n) && !Nat.beq (2 * k) n) && Nat.blt ((8 * k + 3 * n) / 16) n && Nat.blt ((8 * k + 5 * n) / 16) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.blt (3 * n) (8 * k) && Nat.blt (8 * k) (5 * n) && !Nat.beq (2 * k) n) && Nat.blt ((8 * k - n) / 8) n && Nat.blt ((8 * k + n) / 8) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.blt (2 * n) (8 * k) && Nat.blt (8 * k) (3 * n)) && Nat.blt ((8 * k + 3 * n) / 8) n && Nat.blt ((8 * k + n) / 8) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.blt (5 * n) (8 * k) && Nat.blt (8 * k) (6 * n)) && Nat.blt ((8 * k - n) / 8) n && Nat.blt ((8 * k - 3 * n) / 8) n)

def xeF (n k : ℕ) : ℕ := xeA n k + cond (Nat.beq (n % 8) 0) (xeB n k) 0

def xspF (n k : ℕ) : ℕ := cond (Nat.beq (96 * k % n) 0) (xsp n k) 0

def wtF (n k : ℕ) : ℕ := cond (Nat.beq (8 * k) (5 * n)) 0 (cond (Nat.beq (2 * k) n) 2 4)
def ubF (n k : ℕ) : ℕ := bn (!Nat.beq (8 * k) (3 * n) && !Nat.beq (8 * k) (4 * n) && !Nat.beq (8 * k) (5 * n))

def cond_eq_ite (p : Prop) [Decidable p] (a b : ℕ) : cond (decide p) a b = if p then a else b := by
  by_cases h : p <;> simp [h]

def bn_eq (p : Prop) [Decidable p] : bn (decide p) = b2n p := by
  unfold bn b2n; by_cases h : p <;> simp [h]

def ble_d (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]
def mnF_eq (a b : ℕ) : mnF a b = min a b := by
  unfold mnF; rw [ble_d, cond_eq_ite, Nat.min_def]

def cIF_eq (n A B : ℕ) : cIF n A B = cI n A B := by unfold cIF cI; rw [mnF_eq]

def blt_d (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.blt_eq]
def beq_d (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]

def c1F_eq (n k : ℕ) : c1F n k = c1f n k := by
  simp only [c1F, c1a, c1r, c1m, c1t, c1f, blt_d, beq_d, ← Bool.decide_and, cond_eq_ite, bn_eq, mnF_eq, cIF_eq, and_assoc]

def c2F_eq (n k : ℕ) : c2F n k = c2f n k := by
  simp only [c2F, c2l, c2h, c2f, blt_d, beq_d, ← Bool.decide_and, ← Bool.decide_or, cond_eq_ite, bn_eq, cIF_eq, and_assoc]

def ngF_eq (n k : ℕ) : ngF n k = ng n k := by
  simp only [ngF, ng, beq_d, cond_eq_ite]

def xeF_eq (n k : ℕ) : xeF n k = xe n k := by
  by_cases h8 : n % 8 = 0 <;>
  simp only [xeF, xeA, xeB, xe, h8, blt_d, beq_d, ← Bool.decide_and, ← decide_not, cond_eq_ite, bn_eq, cIF_eq, and_assoc, b2n, ne_eq, true_and, false_and, if_true, if_false, Nat.add_zero, Nat.add_assoc]

def xspF_eq {n : ℕ} (hn : 0 < n) (k : ℕ) : xspF n k = xsp n k := by
  unfold xspF
  rw [beq_d, cond_eq_ite]
  split_ifs with h
  · rfl
  · unfold xsp
    symm
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro t _ ht
    simp only [xcond, Bool.and_eq_true, beq_iff_eq] at ht
    exact h (by rw [ht.1.1]; exact Nat.mul_mod_left _ _)

def wtF_eq (n k : ℕ) : wtF n k = wt n k := by
  simp only [wtF, wt, beq_d, cond_eq_ite]
def ubF_eq (n k : ℕ) : ubF n k = ub n k := by
  simp only [ubF, ub, beq_d, ← Bool.decide_and, ← decide_not, bn_eq, b2n, ne_eq, and_assoc]

end OMA.Aux338423
namespace OMA.Aux338423
open OMA.S_oeis_a338423

def ueA (n k : ℕ) : ℕ :=
  bn ((Nat.blt (2 * n) (8 * k) && Nat.blt (8 * k) (6 * n) && !Nat.beq (2 * k) n && !Nat.beq (8 * k) (3 * n) && !Nat.beq (8 * k) (5 * n) && (Nat.beq (n % 2) 0 || Nat.blt (8 * k) (3 * n) || Nat.blt (5 * n) (8 * k))) && Nat.blt (n - k) n)

def ueB (n k : ℕ) : ℕ :=
  bn ((Nat.beq (n % 8) 0 && Nat.blt n (8 * k) && Nat.blt (8 * k) (4 * n) && !Nat.beq (8 * k) (2 * n) && !Nat.beq (8 * k) (3 * n) && !Nat.beq (16 * k) (5 * n)) && Nat.blt (k + 3 * (n / 8)) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.blt (4 * n) (8 * k) && Nat.blt (8 * k) (7 * n) && !Nat.beq (8 * k) (5 * n) && !Nat.beq (8 * k) (6 * n) && !Nat.beq (16 * k) (11 * n)) && Nat.blt (k - 3 * (n / 8)) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.blt (2 * n) (8 * k) && Nat.blt (8 * k) (4 * n) && !Nat.beq (8 * k) (3 * n)) && Nat.blt (k + 2 * (n / 8)) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.blt (4 * n) (8 * k) && Nat.blt (8 * k) (6 * n) && !Nat.beq (8 * k) (5 * n)) && Nat.blt (k - 2 * (n / 8)) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.blt (3 * n) (8 * k) && Nat.blt (8 * k) (4 * n) && !Nat.beq (16 * k) (7 * n)) && Nat.blt (k + n / 8) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.blt (4 * n) (8 * k) && Nat.blt (8 * k) (5 * n) && !Nat.beq (16 * k) (9 * n)) && Nat.blt (k - n / 8) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.blt (3 * n) (8 * k) && Nat.blt (8 * k) (4 * n)) && Nat.blt (5 * (n / 8)) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.blt (4 * n) (8 * k) && Nat.blt (8 * k) (5 * n)) && Nat.blt (3 * (n / 8)) n)

def ueF (n k : ℕ) : ℕ := ueA n k + cond (Nat.beq (n % 8) 0) (ueB n k) 0

def uspF (n k : ℕ) : ℕ := cond (Nat.beq (96 * k % n) 0) (usp n k) 0

def ueF_eq (n k : ℕ) : ueF n k = ue n k := by
  by_cases h8 : n % 8 = 0 <;>
  simp only [ueF, ueA, ueB, ue, h8, blt_d, beq_d, ← Bool.decide_and, ← Bool.decide_or, ← decide_not, bn_eq, b2n, ne_eq, and_assoc, or_assoc, cond_eq_ite, true_and, false_and, if_true, if_false, Nat.add_zero, Nat.add_assoc]

def uspF_eq (n k : ℕ) : uspF n k = usp n k := by
  unfold uspF usp
  rw [beq_d, cond_eq_ite]
  split_ifs <;> rfl

def termF (n k : ℕ) : ℕ :=
  wtF n k * (c1F n k + c2F n k + c1F n (ngF n k) - xeF n k - xspF n k - ueF n k - uspF n k + 1) + wtF n k * ubF n k

def sumB (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => sumB f k (acc + f k)

def sumB_eq (f : ℕ → ℕ) (n acc : ℕ) : sumB f n acc = acc + ∑ k ∈ Finset.range n, f k := by
  induction n generalizing acc with
  | zero => simp [sumB]
  | succ n ih => rw [sumB, ih, Finset.sum_range_succ]; lia

def edge_T {n : ℕ} (hn : 0 < n) : edgeCount n = sumB (termF n) n 0 := by
  rw [edge_sum hn, sumB_eq, Nat.zero_add]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk : k < n := Finset.mem_range.1 hk
  have e := PP_card hn k hk
  rw [c1_card hn hk, c2_card hn hk, c3_card hn hk, X13_card hn hk, U2_card hn hk] at e
  unfold termF xf uf at *
  rw [c1F_eq, c1F_eq, c2F_eq, ngF_eq, xeF_eq, xspF_eq hn, ueF_eq, uspF_eq, wtF_eq, ubF_eq]
  congr 2
  lia

end OMA.Aux338423
